module

public import LeanGateway.ScalarContinuous
public import LeanGateway.WishartAffine
public import LeanGateway.WishartLaplaceUniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ComplexOrder BigOperators

namespace LeanGateway.WishartRankOne

open WishartLaplaceUniqueness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The full positive-shape scalar residual in a coordinate Wishart step. -/
def residualMeasure (β : ℝ) (t : ℝ≥0) (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun y => ENNReal.ofReal (affineGammaDensity β 1 t c y))

theorem residualMeasure_probability {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) : IsProbabilityMeasure (residualMeasure β t c) := by
  have hi := integrableOn_affineGammaDensity hβ 1 ht hc
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] affineGammaDensity β 1 t c :=
    ae_of_all _ (affineGammaDensity_nonneg hβ 1 t hc)
  have hm : (∫ y in Ioi (0 : ℝ), affineGammaDensity β 1 t c y) = 1 := by
    simpa using integral_affineGammaDensity_laplace hβ 1 ht hc (s := 0) le_rfl
  constructor
  rw [residualMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, hm, ENNReal.ofReal_one]

theorem residualMeasure_ae_pos (β c : ℝ) (t : ℝ≥0) :
    ∀ᵐ y ∂residualMeasure β t c, 0 < y := by
  have hac : residualMeasure β t c ≪ volume.restrict (Ioi (0 : ℝ)) :=
    withDensity_absolutelyContinuous _ _
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono hac.ae_le

theorem integral_residualMeasure_laplace {β c s : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    (∫ y, Real.exp (-(s * y)) ∂residualMeasure β t c) =
      (1 / (1 + s * (t : ℝ))) ^ β * Real.exp (-(c * s / (1 + s * (t : ℝ)))) := by
  change (∫ y, Real.exp (-(s * y)) ∂(volume.restrict (Ioi (0 : ℝ))).withDensity
    (ENNReal.ofReal ∘ affineGammaDensity β 1 t c)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (measurable_affineGammaDensity β 1 t c))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [Function.comp_apply, ENNReal.toReal_ofReal (affineGammaDensity_nonneg hβ 1 t hc _), smul_eq_mul]
  simpa using integral_affineGammaDensity_laplace hβ 1 ht hc hs

def residualProbability {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) : ProbabilityMeasure ℝ≥0 := by
  letI := residualMeasure_probability hβ ht hc
  exact ⟨(residualMeasure β t c).map Real.toNNReal, inferInstance⟩

theorem integral_residualProbability_laplace {β c s : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    (∫ y : ℝ≥0, Real.exp (-(s * y)) ∂(residualProbability hβ ht hc)) =
      (1 / (1 + s * (t : ℝ))) ^ β * Real.exp (-(c * s / (1 + s * (t : ℝ)))) := by
  change (∫ y, Real.exp (-(s * (y : ℝ)))
    ∂(residualMeasure β t c).map Real.toNNReal) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hEq : (fun y : ℝ => Real.exp (-(s * (Real.toNNReal y : ℝ)))) =ᵐ[residualMeasure β t c]
      (fun y => Real.exp (-(s * y))) := by
    filter_upwards [residualMeasure_ae_pos β c t] with y hy
    rw [Real.coe_toNNReal y hy.le]
  rw [integral_congr_ae hEq]
  exact integral_residualMeasure_laplace hβ ht hc hs

variable {n : ℕ}

/-- A rectangular factor realizing the bordered Schur completion. -/
def schurFactor (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin n) ℂ :=
  fun i j => Fin.cases (star (w j)) (fun k => L k j) i

/-- The bordered matrix with complement LL*, cross block Lw, and scalar
Schur residual c. It is positive for every c≥0 and every vector w. -/
def schurCompletion (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (c : ℝ≥0) :
    PSDCone (n + 1) := by
  refine ⟨schurFactor L w * (schurFactor L w)ᴴ +
    (c : ℝ) • Matrix.single 0 0 1, ?_⟩
  apply (Matrix.posSemidef_self_mul_conjTranspose _).add
  apply Matrix.PosSemidef.smul _ c.property
  rw [Matrix.single_eq_single_vecMulVec_single]
  simpa only [Pi.star_single, star_one] using
    Matrix.posSemidef_vecMulVec_self_star (Pi.single (0 : Fin (n + 1)) (1 : ℂ))

theorem continuous_schurFactor (L : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (schurFactor L) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · exact (continuous_apply j).star
  · exact continuous_const

theorem continuous_schurCompletion (L : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun p : ℝ≥0 × (Fin n → ℂ) => schurCompletion L p.2 p.1) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : ℝ≥0 × (Fin n → ℂ) =>
    schurFactor L p.2 * (schurFactor L p.2)ᴴ + (p.1 : ℝ) • Matrix.single 0 0 1)
  exact (((continuous_schurFactor L).comp continuous_snd).matrix_mul
    ((continuous_schurFactor L).comp continuous_snd).matrix_conjTranspose).add
    ((NNReal.continuous_coe.comp continuous_fst).smul continuous_const)

/-- A genuine positive matrix probability for every β>0, obtained from an
arbitrary vector law and the independent noncentral scalar residual. -/
def schurCompletionProbability {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (L : Matrix (Fin n) (Fin n) ℂ)
    (ν : ProbabilityMeasure (Fin n → ℂ)) : ProbabilityMeasure (PSDCone (n + 1)) :=
  ⟨((residualProbability hβ ht hc).toMeasure.prod ν.toMeasure).map
    (fun p => schurCompletion L p.2 p.1), inferInstance⟩

theorem integral_real_quadratic (A B C : ℝ) (hA : 0 < A) :
    (∫ x : ℝ, Real.exp (-A * x ^ 2 + B * x + C)) =
      Real.sqrt (Real.pi / A) * Real.exp (C + B ^ 2 / (4 * A)) := by
  have heq (x : ℝ) : -A * x ^ 2 + B * x + C =
      -A * (x - B / (2 * A)) ^ 2 + (C + B ^ 2 / (4 * A)) := by
    field_simp
    ring
  simp_rw [heq, Real.exp_add]
  rw [integral_mul_const, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-A * x ^ 2)),
    integral_gaussian]

/-- Exact scalar Gaussian quadratic-and-linear transform used in a coordinate step. -/
theorem integral_gaussian_quadratic_linear (s r m t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ g : ℝ, Real.exp (-s * (m + Real.sqrt t * g) ^ 2 -
      2 * r * (m + Real.sqrt t * g)) ∂gaussianReal 0 (1 / 2)) =
      (Real.sqrt (1 + s * t))⁻¹ *
        Real.exp (-(s * m ^ 2 + 2 * r * m - t * r ^ 2) / (1 + s * t)) := by
  have hA : 0 < 1 + s * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs ht)
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hpdf (g : ℝ) : gaussianPDFReal 0 (1 / 2) g =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-g ^ 2) := by
    unfold gaussianPDFReal
    norm_num
    ring_nf
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  calc
    _ = (Real.sqrt Real.pi)⁻¹ *
        ∫ g : ℝ, Real.exp (-(1 + s * t) * g ^ 2 +
          (-2 * Real.sqrt t * (s * m + r)) * g + (-s * m ^ 2 - 2 * r * m)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro g
      dsimp only
      rw [hpdf, mul_assoc, ← Real.exp_add]
      congr 2
      ring_nf
      rw [hsq]
    _ = _ := by
      rw [integral_real_quadratic _ _ _ hA]
      have hnorm : (Real.sqrt Real.pi)⁻¹ * Real.sqrt (Real.pi / (1 + s * t)) =
          (Real.sqrt (1 + s * t))⁻¹ := by
        rw [Real.sqrt_div Real.pi_pos.le]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      have hexp : -s * m ^ 2 - 2 * r * m +
          (-2 * Real.sqrt t * (s * m + r)) ^ 2 / (4 * (1 + s * t)) =
          -(s * m ^ 2 + 2 * r * m - t * r ^ 2) / (1 + s * t) := by
        field_simp
        ring_nf
        simp only [hsq]
        ring
      rw [← mul_assoc, hnorm, hexp]

/-- The full finite Gaussian calculation factors into the checked scalar identities. -/
theorem integral_gaussian_product_quadratic_linear {ι : Type*} [Fintype ι]
    (s t : ℝ) (r m : ι → ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ z : ι → ℝ, Real.exp (∑ i, (-s * (m i + Real.sqrt t * z i) ^ 2 -
      2 * r i * (m i + Real.sqrt t * z i)))
      ∂Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))) =
      (Real.sqrt (1 + s * t))⁻¹ ^ Fintype.card ι *
        Real.exp (∑ i, (-(s * m i ^ 2 + 2 * r i * m i - t * r i ^ 2) / (1 + s * t))) := by
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) =>
    Real.exp (-s * (m i + Real.sqrt t * x) ^ 2 - 2 * r i * (m i + Real.sqrt t * x)))]
  simp_rw [integral_gaussian_quadratic_linear s _ _ t hs ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [Finset.card_univ]

def gaussianVectorMap (t : ℝ≥0) (w₀ : Fin n → ℂ)
    (z : (Fin n × Bool) → ℝ) : Fin n → ℂ :=
  fun i => w₀ i + (Real.sqrt (t : ℝ) * z (i, false) : ℝ) +
    Complex.I * (Real.sqrt (t : ℝ) * z (i, true) : ℝ)

/-- Independent real and imaginary coordinates each have variance t/2. -/
def vectorGaussian (t : ℝ≥0) (w₀ : Fin n → ℂ) : ProbabilityMeasure (Fin n → ℂ) :=
  ⟨(Measure.pi (fun _ : Fin n × Bool => gaussianReal 0 (1 / 2))).map
    (gaussianVectorMap t w₀), inferInstance⟩

theorem measurable_vectorGaussian_map (t : ℝ≥0) (w₀ : Fin n → ℂ) :
    Measurable (gaussianVectorMap t w₀) := by
  unfold gaussianVectorMap
  fun_prop

def realCoordinates (w : Fin n → ℂ) (i : Fin n × Bool) : ℝ :=
  if i.2 then (w i.1).im else (w i.1).re

@[simp] theorem realCoordinates_gaussianVectorMap (t : ℝ≥0) (w₀ : Fin n → ℂ)
    (z : (Fin n × Bool) → ℝ) (i : Fin n × Bool) :
    realCoordinates (gaussianVectorMap t w₀ z) i =
      realCoordinates w₀ i + Real.sqrt (t : ℝ) * z i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [realCoordinates, gaussianVectorMap, Complex.mul_re, Complex.mul_im]

def vectorExponent (s : ℝ) (r : (Fin n × Bool) → ℝ) (w : Fin n → ℂ) : ℝ :=
  ∑ i, (-s * realCoordinates w i ^ 2 - 2 * r i * realCoordinates w i)

theorem integral_vectorGaussian_quadratic_linear (s : ℝ) (hs : 0 ≤ s)
    (t : ℝ≥0) (r : (Fin n × Bool) → ℝ) (w₀ : Fin n → ℂ) :
    (∫ w, Real.exp (vectorExponent s r w) ∂(vectorGaussian t w₀)) =
      (1 / (1 + s * (t : ℝ))) ^ n * Real.exp
        (∑ i, (-(s * realCoordinates w₀ i ^ 2 + 2 * r i * realCoordinates w₀ i -
          (t : ℝ) * r i ^ 2) / (1 + s * (t : ℝ)))) := by
  change (∫ w, Real.exp (vectorExponent s r w) ∂
    (Measure.pi (fun _ : Fin n × Bool => gaussianReal 0 (1 / 2))).map
      (gaussianVectorMap t w₀)) = _
  rw [integral_map (measurable_vectorGaussian_map t w₀).aemeasurable
    (by unfold vectorExponent realCoordinates; fun_prop)]
  simp_rw [vectorExponent, realCoordinates_gaussianVectorMap]
  rw [integral_gaussian_product_quadratic_linear s (t : ℝ) r
    (realCoordinates w₀) hs t.property]
  have hA : 0 < 1 + s * (t : ℝ) := by positivity
  have hpow : (Real.sqrt (1 + s * (t : ℝ)))⁻¹ ^ Fintype.card (Fin n × Bool) =
      (1 / (1 + s * (t : ℝ))) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm n 2,
      pow_mul, inv_pow, Real.sq_sqrt hA.le, one_div]
  rw [hpow]

/-- The scalar-residual and Gaussian cross-block transforms combine with
total shape β+n, for every real β>0. -/
theorem integral_joint_schur_transform {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (s : ℝ) (hs : 0 ≤ s)
    (r : (Fin n × Bool) → ℝ) (w₀ : Fin n → ℂ) :
    (∫ p : ℝ≥0 × (Fin n → ℂ), Real.exp (-(s * p.1) + vectorExponent s r p.2)
      ∂(residualProbability hβ ht hc).toMeasure.prod (vectorGaussian t w₀).toMeasure) =
      (1 / (1 + s * (t : ℝ))) ^ (β + n) *
        Real.exp (-(c * s) / (1 + s * (t : ℝ)) +
          ∑ i, (-(s * realCoordinates w₀ i ^ 2 + 2 * r i * realCoordinates w₀ i -
            (t : ℝ) * r i ^ 2) / (1 + s * (t : ℝ)))) := by
  simp_rw [Real.exp_add]
  rw [integral_prod_mul (fun y : ℝ≥0 => Real.exp (-(s * y)))
    (fun w => Real.exp (vectorExponent s r w)), integral_residualProbability_laplace hβ ht hc hs,
    integral_vectorGaussian_quadratic_linear s hs t r w₀]
  have hA : 0 < 1 / (1 + s * (t : ℝ)) := by positivity
  rw [Real.rpow_add hA, Real.rpow_natCast]
  ring

/-- The concrete positive candidate for a coordinate covariance increment:
noncentral scalar gamma residual and independent complex Gaussian cross block.
Its matrix transform is the remaining identification step. -/
def coordinateStepProbability {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (L : Matrix (Fin n) (Fin n) ℂ)
    (w₀ : Fin n → ℂ) : ProbabilityMeasure (PSDCone (n + 1)) :=
  schurCompletionProbability hβ ht hc L (vectorGaussian t w₀)

@[simp] theorem schurCompletion_bottomBlock (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) (i j : Fin n) :
    (schurCompletion L w c).val i.succ j.succ = (L * Lᴴ) i j := by
  simp [schurCompletion, schurFactor, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]

@[simp] theorem schurCompletion_crossBlock (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) (i : Fin n) :
    (schurCompletion L w c).val i.succ 0 = (L *ᵥ w) i := by
  simp [schurCompletion, schurFactor, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Ne.symm (Fin.succ_ne_zero i)]

@[simp] theorem schurCompletion_corner (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) :
    (schurCompletion L w c).val 0 0 = (c : ℂ) + star w ⬝ᵥ w := by
  simp [schurCompletion, schurFactor, Matrix.mul_apply, dotProduct,
    Matrix.conjTranspose_apply, add_comm]

@[simp] theorem schurCompletion_upperCross (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) (i : Fin n) :
    (schurCompletion L w c).val 0 i.succ = star ((L *ᵥ w) i) := by
  simp [schurCompletion, schurFactor, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Ne.symm (Fin.succ_ne_zero i), star_sum, star_mul]

theorem trace_schurCompletion_raw (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ((schurCompletion L w c).val * S).trace =
      ((c : ℂ) + star w ⬝ᵥ w) * S 0 0 +
      (∑ i, (L *ᵥ w) i * S 0 i.succ) +
      (∑ i, star ((L *ᵥ w) i) * S i.succ 0) +
      ∑ i, ∑ j, (L * Lᴴ) i j * S j.succ i.succ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    schurCompletion_corner, schurCompletion_bottomBlock, schurCompletion_crossBlock,
    schurCompletion_upperCross, Finset.sum_add_distrib]
  ring

def blockConstant (L : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  ((L * Lᴴ) * S.submatrix Fin.succ Fin.succ).trace.re

def blockLinear (L : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin n) : ℂ :=
  ∑ i, S 0 i.succ * L i k

def blockRealLinear (L : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin n × Bool) : ℝ :=
  if k.2 then -(blockLinear L S k.1).im else (blockLinear L S k.1).re

theorem cross_trace_blockLinear (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∑ i, (L *ᵥ w) i * S 0 i.succ) = ∑ k, blockLinear L S k * w k := by
  simp only [Matrix.mulVec, dotProduct, blockLinear, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A matrix Laplace test is exactly a scalar residual test plus an isotropic
Gaussian quadratic-and-linear test in the Schur coordinates. -/
theorem trace_schurCompletion (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (c : ℝ≥0) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsHermitian) :
    -((schurCompletion L w c).val * S).trace.re =
      -blockConstant L S - (S 0 0).re * (c : ℝ) +
        vectorExponent (S 0 0).re (blockRealLinear L S) w := by
  have hS0 (i : Fin n) : S i.succ 0 = star (S 0 i.succ) := by
    have h := congrArg star (hS.apply 0 i.succ)
    simpa only [star_star] using h
  have him : (S 0 0).im = 0 := by
    have h := congrArg Complex.im (hS.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hcross : (∑ i, star ((L *ᵥ w) i) * S i.succ 0) =
      star (∑ i, (L *ᵥ w) i * S 0 i.succ) := by
    simp only [star_sum, star_mul, hS0, mul_comm]
  have hConst : (∑ i, ∑ j, (L * Lᴴ) i j * S j.succ i.succ).re = blockConstant L S := rfl
  have hNorm : (star w ⬝ᵥ w).re = ∑ i, ((w i).re ^ 2 + (w i).im ^ 2) := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hVec : vectorExponent (S 0 0).re (blockRealLinear L S) w =
      -(S 0 0).re * (∑ i, ((w i).re ^ 2 + (w i).im ^ 2)) -
      2 * (∑ i, ((blockLinear L S i).re * (w i).re - (blockLinear L S i).im * (w i).im)) := by
    unfold vectorExponent blockRealLinear realCoordinates
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    calc
      _ = ∑ i, (-(S 0 0).re * ((w i).re ^ 2 + (w i).im ^ 2) -
          2 * ((blockLinear L S i).re * (w i).re - (blockLinear L S i).im * (w i).im)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [trace_schurCompletion_raw, hcross, cross_trace_blockLinear]
  simp only [Complex.add_re, hConst, Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, him, mul_zero, sub_zero, hNorm, hVec]
  simp only [Complex.re_sum, Complex.mul_re]
  ring

/-- Exact matrix Laplace transform of the concrete full-β coordinate law,
in block Schur coordinates. The total determinant exponent is β+n. -/
theorem integral_coordinateStepProbability_laplace {β c : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (hc : 0 ≤ c) (L : Matrix (Fin n) (Fin n) ℂ) (w₀ : Fin n → ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.PosSemidef) :
    (∫ Y : PSDCone (n + 1), Real.exp (-(Y.val * S).trace.re) ∂(coordinateStepProbability hβ ht hc L w₀).toMeasure) =
      Real.exp (-blockConstant L S) * (1 / (1 + (S 0 0).re * (t : ℝ))) ^ (β + n) *
        Real.exp (-(c * (S 0 0).re) / (1 + (S 0 0).re * (t : ℝ)) +
          ∑ i, (-((S 0 0).re * realCoordinates w₀ i ^ 2 +
            2 * blockRealLinear L S i * realCoordinates w₀ i -
            (t : ℝ) * blockRealLinear L S i ^ 2) / (1 + (S 0 0).re * (t : ℝ)))) := by
  change (∫ Y, Real.exp (-(Y.val * S).trace.re) ∂
    ((residualProbability hβ ht hc).toMeasure.prod (vectorGaussian t w₀).toMeasure).map
      (fun p => schurCompletion L p.2 p.1)) = _
  rw [integral_map (continuous_schurCompletion L).measurable.aemeasurable
    (by fun_prop)]
  calc
    _ = Real.exp (-blockConstant L S) *
        ∫ p : ℝ≥0 × (Fin n → ℂ), Real.exp (-((S 0 0).re * p.1) +
          vectorExponent (S 0 0).re (blockRealLinear L S) p.2)
          ∂(residualProbability hβ ht hc).toMeasure.prod (vectorGaussian t w₀).toMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      dsimp only
      rw [trace_schurCompletion L _ _ S hS.isHermitian, ← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [integral_joint_schur_transform hβ ht hc _
        (Complex.nonneg_iff.mp (hS.diag_nonneg (i := 0))).1]
      ring

theorem gram_quadratic {k : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) (v : Fin k → ℂ) :
    star v ⬝ᵥ ((A * Aᴴ) *ᵥ v) = star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
  have hstar : star v ᵥ* A = star (Aᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hstar]

theorem norm_square_realCoordinates (z : Fin n → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : Fin n × Bool, realCoordinates z i ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, realCoordinates,
    Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The quadratic correction appearing in the coordinate Sherman--Morrison map. -/
theorem schur_corner_quadratic (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (c : ℝ≥0) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsHermitian) :
    (star (S.col 0) ⬝ᵥ ((schurCompletion L w c).val *ᵥ S.col 0)).re =
      (c : ℝ) * (S 0 0).re ^ 2 +
        ∑ i, ((S 0 0).re * realCoordinates w i + blockRealLinear L S i) ^ 2 := by
  have hS0 (i : Fin n) : S i.succ 0 = star (S 0 i.succ) := by
    have h := congrArg star (hS.apply 0 i.succ)
    simpa only [star_star] using h
  have him : (S 0 0).im = 0 := by
    have h := congrArg Complex.im (hS.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hAv (k : Fin n) : ((schurFactor L w)ᴴ *ᵥ S.col 0) k =
      w k * S 0 0 + star (blockLinear L S k) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      schurFactor, Fin.cases_zero, Fin.cases_succ, star_star, Matrix.col_apply,
      blockLinear, star_sum, star_mul, hS0]
  have hCoord (i : Fin n × Bool) :
      realCoordinates ((schurFactor L w)ᴴ *ᵥ S.col 0) i =
        (S 0 0).re * realCoordinates w i + blockRealLinear L S i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp only [realCoordinates, blockRealLinear, Bool.false_eq_true, ↓reduceIte,
      hAv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, him, mul_zero, sub_zero] <;> ring
  change (star (S.col 0) ⬝ᵥ ((schurFactor L w * (schurFactor L w)ᴴ +
    (c : ℝ) • Matrix.single 0 0 1) *ᵥ S.col 0)).re = _
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, gram_quadratic,
    norm_square_realCoordinates]
  simp_rw [hCoord]
  have hcorner : (star (S.col 0) ⬝ᵥ (((c : ℝ) • Matrix.single 0 0 1) *ᵥ S.col 0)).re =
      (c : ℝ) * (S 0 0).re ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul]
    simp only [Matrix.single_mulVec_eq, one_mul, dotProduct_smul, dotProduct_single,
      Pi.star_apply, Matrix.col_apply]
    have hS00 : S 0 0 = ((S 0 0).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using him
    rw [hS00]
    simp [Complex.real_smul, smul_eq_mul, pow_two]
  rw [hcorner, add_comm]

open WishartAffine

theorem covarianceRiccati_coordinate_real (t : ℝ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsHermitian)
    (hA : 1 + t * (S 0 0).re ≠ 0) :
    covarianceRiccati (coordinateCovariance t 0) S =
      S - (t / (1 + t * (S 0 0).re)) • (S * Matrix.single 0 0 1 * S) := by
  have him : (S 0 0).im = 0 := by
    have h := congrArg Complex.im (hS.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hS00 : S 0 0 = ((S 0 0).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him
  have hd : 1 + (t : ℂ) * S 0 0 = ((1 + t * (S 0 0).re : ℝ) : ℂ) := by
    rw [hS00]
    push_cast
    rfl
  have hc : 1 + (t : ℂ) * S 0 0 ≠ 0 := hd ▸ Complex.ofReal_ne_zero.mpr hA
  rw [covarianceRiccati_coordinate t 0 S hc]
  congr 1
  rw [coordinateCovariance, mul_smul_comm, smul_mul_assoc]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul]
  rw [hd]
  push_cast
  ring

theorem scalar_coordinate_exponent_identity {ι : Type*} [Fintype ι]
    (C c s t : ℝ) (m r : ι → ℝ) (hA : 1 + t * s ≠ 0) :
    -C - s * c + (∑ i, (-s * m i ^ 2 - 2 * r i * m i)) +
        t / (1 + t * s) * (c * s ^ 2 + ∑ i, (s * m i + r i) ^ 2) =
      -C - c * s / (1 + t * s) +
        ∑ i, (-(s * m i ^ 2 + 2 * r i * m i - t * r i ^ 2) / (1 + t * s)) := by
  have hInv := mul_inv_cancel₀ hA
  have hconst : -s * c + t / (1 + t * s) * (c * s ^ 2) = -c * s / (1 + t * s) := by
    simp only [div_eq_mul_inv]
    linear_combination (s * c) * hInv
  have hterm (i : ι) : (-s * m i ^ 2 - 2 * r i * m i) +
      t / (1 + t * s) * (s * m i + r i) ^ 2 =
      -(s * m i ^ 2 + 2 * r i * m i - t * r i ^ 2) / (1 + t * s) := by
    simp only [div_eq_mul_inv]
    linear_combination (s * m i ^ 2 + 2 * r i * m i) * hInv
  calc
    _ = -C + (-s * c + t / (1 + t * s) * (c * s ^ 2)) +
        ∑ i, ((-s * m i ^ 2 - 2 * r i * m i) + t / (1 + t * s) * (s * m i + r i) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = _ := by simp only [hconst, hterm]; ring

theorem trace_corner_quad (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsHermitian) :
    (X * (S * Matrix.single 0 0 1 * S)).trace =
      star (S.col 0) ⬝ᵥ (X *ᵥ S.col 0) := by
  rw [Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
    Matrix.mulVec_single_one, Matrix.vecMulVec_mul, Matrix.single_one_vecMul]
  have hrow : S.row 0 = star (S.col 0) := by
    funext i
    exact (hS.apply 0 i).symm
  rw [hrow, trace_mul_rankOne]

theorem coordinate_exponent (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (c : ℝ≥0) (t : ℝ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hS : S.IsHermitian) (hA : 1 + t * (S 0 0).re ≠ 0) :
    -((schurCompletion L w c).val * covarianceRiccati (coordinateCovariance t 0) S).trace.re =
      -blockConstant L S - (c : ℝ) * (S 0 0).re / (1 + t * (S 0 0).re) +
        ∑ i, (-((S 0 0).re * realCoordinates w i ^ 2 +
          2 * blockRealLinear L S i * realCoordinates w i - t * blockRealLinear L S i ^ 2) /
            (1 + t * (S 0 0).re)) := by
  have hupdate :
      -((schurCompletion L w c).val * covarianceRiccati (coordinateCovariance t 0) S).trace.re =
        -((schurCompletion L w c).val * S).trace.re +
          t / (1 + t * (S 0 0).re) *
            (star (S.col 0) ⬝ᵥ ((schurCompletion L w c).val *ᵥ S.col 0)).re := by
    rw [covarianceRiccati_coordinate_real t S hS hA, Matrix.mul_sub, mul_smul_comm,
      Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, trace_corner_quad _ S hS]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hupdate, trace_schurCompletion L w c S hS, schur_corner_quadratic L w c S hS]
  exact scalar_coordinate_exponent_identity _ _ _ _ (realCoordinates w) (blockRealLinear L S) hA

/-- The concrete coordinate probability has the canonical noncentral Wishart
matrix transform. In dimension n+1 its shape is exactly β+n. -/
theorem integral_coordinateStepProbability_canonical {β : ℝ} (hβ : 0 < β) {t : ℝ≥0}
    (ht : 0 < t) (c : ℝ≥0) (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.PosSemidef) :
    (∫ Y : PSDCone (n + 1), Real.exp (-(Y.val * S).trace.re)
      ∂(coordinateStepProbability hβ ht c.property L w).toMeasure) =
      (covarianceDenominator (coordinateCovariance (t : ℝ) 0) S).det.re ^ (-(β + n)) *
        Real.exp (-((schurCompletion L w c).val *
          covarianceRiccati (coordinateCovariance (t : ℝ) 0) S).trace.re) := by
  have hs : 0 ≤ (S 0 0).re := (Complex.nonneg_iff.mp (hS.diag_nonneg (i := 0))).1
  have hA : 0 < 1 + (t : ℝ) * (S 0 0).re := by positivity
  rw [integral_coordinateStepProbability_laplace hβ ht c.property L w S hS,
    coordinate_exponent L w c (t : ℝ) S hS.isHermitian hA.ne',
    det_covarianceDenominator_coordinate]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [show -blockConstant L S - (c : ℝ) * (S 0 0).re / (1 + (t : ℝ) * (S 0 0).re) +
      (∑ i, (-((S 0 0).re * realCoordinates w i ^ 2 +
        2 * blockRealLinear L S i * realCoordinates w i - (t : ℝ) * blockRealLinear L S i ^ 2) /
          (1 + (t : ℝ) * (S 0 0).re))) =
      -blockConstant L S + (-(c : ℝ) * (S 0 0).re / (1 + (t : ℝ) * (S 0 0).re) +
        ∑ i, (-((S 0 0).re * realCoordinates w i ^ 2 +
          2 * blockRealLinear L S i * realCoordinates w i - (t : ℝ) * blockRealLinear L S i ^ 2) /
            (1 + (t : ℝ) * (S 0 0).re))) by ring, Real.exp_add]
  simp only [mul_comm (S 0 0).re (t : ℝ), one_div, ← Real.rpow_neg_eq_inv_rpow]
  simp_rw [Real.exp_add]
  simp only [neg_mul, mul_assoc, mul_comm, mul_left_comm]
  rfl

end

end LeanGateway.WishartRankOne
