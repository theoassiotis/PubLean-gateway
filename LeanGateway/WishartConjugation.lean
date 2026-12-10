module

public import LeanGateway.WishartSemigroupAlgebra
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace LeanGateway.WishartBoundary

open WishartAffine WishartLaplaceUniqueness

noncomputable section

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def conjAlg (U : Matrix.unitaryGroup (Fin n) ℂ) :=
  Unitary.conjStarAlgAut ℂ Mat U

private theorem conjAlg_real_smul (U : Matrix.unitaryGroup (Fin n) ℂ) (t : ℝ) (M : Mat) :
    conjAlg U (t • M) = t • conjAlg U M := by
  simp only [conjAlg, Unitary.conjStarAlgAut_apply, mul_smul_comm, smul_mul_assoc]

private theorem conjAlg_denominator (U : Matrix.unitaryGroup (Fin n) ℂ) (t : ℝ) (S : Mat) :
    conjAlg U (denominator t S) = denominator t (conjAlg U S) := by
  simp only [denominator, map_add, map_one, conjAlg_real_smul]

private theorem conjAlg_inv (U : Matrix.unitaryGroup (Fin n) ℂ) {M : Mat} (hM : IsUnit M) :
    (conjAlg U M)⁻¹ = conjAlg U M⁻¹ := by
  apply inv_eq_left_inv
  rw [← map_mul, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM), map_one]

private theorem conjAlg_trace (U : Matrix.unitaryGroup (Fin n) ℂ) (M : Mat) :
    (conjAlg U M).trace = M.trace := by
  rw [conjAlg, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul]

private theorem conjAlg_det (U : Matrix.unitaryGroup (Fin n) ℂ) (M : Mat) :
    (conjAlg U M).det = M.det := by
  have hU : (U : Mat) * star (U : Mat) = 1 := Unitary.mul_star_self_of_mem U.property
  have hdet : (U : Mat).det * (star (U : Mat)).det = 1 := by
    rw [← det_mul, hU, det_one]
  rw [conjAlg, Unitary.conjStarAlgAut_apply, det_mul, det_mul]
  calc
    _ = ((U : Mat).det * (star (U : Mat)).det) * M.det := by ring
    _ = _ := by rw [hdet, one_mul]

private theorem conjAlg_affineRiccati (U : Matrix.unitaryGroup (Fin n) ℂ)
    (u : ℝ) {v : ℝ} (hv : 0 ≤ v) {S : Mat} (hS : S.PosSemidef) :
    conjAlg U (affineRiccati u v S) = affineRiccati u v (conjAlg U S) := by
  simp only [affineRiccati, riccati, conjAlg_real_smul, map_mul,
    ← conjAlg_inv U (denominator_isUnit hv hS), conjAlg_denominator]

private theorem conjAlg_posSemidef (U : Matrix.unitaryGroup (Fin n) ℂ) {S : Mat}
    (hS : S.PosSemidef) : (conjAlg U S).PosSemidef := by
  rw [conjAlg, Unitary.conjStarAlgAut_apply]
  exact hS.mul_mul_conjTranspose_same (U : Mat)

/-- Simultaneous unitary conjugation of start and test preserves the affine transform. -/
theorem laplace_conjugation_invariant (a u : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (X : Mat) {S : Mat} (hS : S.PosSemidef) :
    laplace a u v ((U : Mat) * X * (U : Mat)ᴴ) ((U : Mat) * S * (U : Mat)ᴴ) =
      laplace a u v X S := by
  change laplace a u v (conjAlg U X) (conjAlg U S) = _
  unfold laplace prefactor
  rw [← conjAlg_denominator, conjAlg_det, ← conjAlg_affineRiccati U u hv hS,
    ← map_mul, conjAlg_trace]

/-- Unitary equivariance of a matrix transition follows from its exact affine Laplace law. -/
theorem affineKernel_equivariant {a u v : ℝ} (hv : 0 ≤ v)
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    (hK : HasAffineKernelLaplace a u v K) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : PSDCone n → PSDCone n) (hf : Measurable f)
    (hval : ∀ X, (f X).val = (U : Mat) * X.val * (U : Mat)ᴴ) (X : PSDCone n) :
    K (f X) = (K X).map f := by
  have hP : IsProbabilityMeasure ((K X).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply measure_eq_of_psd_laplace_eq
  intro S hS
  let S' : Mat := conjAlg (star U) S
  have hS' := conjAlg_posSemidef (star U) hS
  have hUD : conjAlg U S' = S := by
    change Unitary.conjStarAlgAut ℂ Mat U (Unitary.conjStarAlgAut ℂ Mat (star U) S) = S
    rw [← Unitary.conjStarAlgAut_mul_apply, Unitary.mul_star_self, map_one]
    rfl
  have hleft : (∫ Y, Real.exp (-(Y.val * S).trace.re) ∂(K (f X))) =
      laplace a u v (f X).val S := hK (f X) S hS
  have hright : (∫ Y, Real.exp (-(Y.val * S').trace.re) ∂(K X)) =
      laplace a u v X.val S' := hK X S' hS'
  have hTest (Y : PSDCone n) : Real.exp (-((f Y).val * S).trace.re) =
      Real.exp (-(Y.val * S').trace.re) := by
    rw [hval]
    change Real.exp (-((conjAlg U Y.val) * S).trace.re) = _
    rw [← hUD, ← map_mul, conjAlg_trace]
  have hIntMap := integral_map hf.aemeasurable
    (show AEStronglyMeasurable (fun Y : PSDCone n => Real.exp (-(Y.val * S).trace.re)) ((K X).map f)
      from (laplaceTest S hS).continuous.measurable.aestronglyMeasurable)
  rw [hleft, hIntMap]
  simp_rw [hTest]
  rw [hright, hval X]
  change laplace a u v (conjAlg U X.val) S = _
  rw [← hUD]
  exact laplace_conjugation_invariant a u hv U X.val hS'

/-- Real diagonal matrices, used both for tests and the spectral section. -/
def realDiagonal (s : Fin n → ℝ) : Mat := Matrix.diagonal fun i => (s i : ℂ)

theorem realDiagonal_posSemidef {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (realDiagonal s).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hs i)

theorem denominator_realDiagonal (v : ℝ) (s : Fin n → ℝ) :
    denominator v (realDiagonal s) = realDiagonal fun i => 1 + v * s i := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [denominator, realDiagonal, Complex.real_smul]
  · simp [denominator, realDiagonal, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

theorem affineRiccati_realDiagonal (u : ℝ) {v : ℝ} (hv : 0 ≤ v) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) :
    affineRiccati u v (realDiagonal s) = realDiagonal fun i => u * (s i / (1 + v * s i)) := by
  let d (i : Fin n) := 1 + v * s i
  have hd (i : Fin n) : d i ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv (hs i))).ne'
  have hInv : (realDiagonal d)⁻¹ = realDiagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    simp only [realDiagonal, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, inv_mul_cancel₀ (hd _),
      Complex.ofReal_one]
    exact Matrix.diagonal_one
  rw [affineRiccati, riccati, denominator_realDiagonal, show (fun i => 1 + v * s i) = d from rfl, hInv]
  simp only [realDiagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul,
    Complex.ofReal_mul, div_eq_mul_inv, Complex.ofReal_inv, d]
  rfl

theorem prefactor_realDiagonal (a : ℝ) {v : ℝ} (hv : 0 ≤ v) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) :
    prefactor a v (realDiagonal s) = ∏ i, (1 + v * s i) ^ (-a) := by
  rw [prefactor, denominator_realDiagonal, realDiagonal, Matrix.det_diagonal, ← Complex.ofReal_prod,
    Complex.ofReal_re]
  exact (Real.finsetProd_rpow _ _ (fun i _ => add_nonneg zero_le_one (mul_nonneg hv (hs i))) _).symm

end

end LeanGateway.WishartBoundary
