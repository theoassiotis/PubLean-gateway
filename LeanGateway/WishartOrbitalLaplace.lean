import LeanGateway.WishartSpectralAndreief
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.Analytic.IsolatedZeros
import ISDE.Approximation.RadialFourierTest
import ISDE.Approximation.RankOneSpline
import OrbitalBeta.Foundations.FiniteJointLaplaceAnalytic
import OrbitalBeta.Foundations.EntireRealSliceUniqueness
import OrbitalBeta.Foundations.JointDiagonalVector
import ISDE.Approximation.OrbitalHCIZ
import ISDE.Intertwiners.HaarCornerDiagonals

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators NNReal

namespace LeanGateway.WishartOrbitalLaplace

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations
open ISDE.Approximation

noncomputable section
set_option backward.isDefEq.respectTransparency false

def complexDescendingVandermonde {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  (Matrix.vandermonde (fun i => -z i)).det

def complexAngularVandermonde {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  Complex.I ^ degree n * complexDescendingVandermonde z

private theorem sum_fin_indices (n : ℕ) : (∑ i : Fin n, i.val) = degree n := by
  rw [degree_eq, ← Finset.sum_range_id]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n

theorem det_vandermonde_scale {n : ℕ} (a : ℂ) (z : Fin n → ℂ) :
    (Matrix.vandermonde (fun i => a * z i)).det =
      a ^ degree n * (Matrix.vandermonde z).det := by
  have hM : Matrix.vandermonde (fun i => a * z i) =
      Matrix.vandermonde z * Matrix.diagonal (fun j : Fin n => a ^ j.val) := by
    ext i j
    simp [Matrix.vandermonde_apply, Matrix.mul_diagonal, mul_pow, mul_comm]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, sum_fin_indices, mul_comm]

theorem complexAngularVandermonde_imaginary {n : ℕ} (s : Fin n → ℝ) :
    complexAngularVandermonde (fun i => Complex.I * (s i : ℂ)) =
      (vandermonde s : ℂ) := by
  have hM : Matrix.vandermonde (fun i => (s i : ℂ)) =
      (Matrix.vandermonde s).map Complex.ofRealHom := by
    ext i j
    simp [Matrix.vandermonde_apply]
  unfold complexAngularVandermonde complexDescendingVandermonde
  simp only [← neg_mul]
  rw [det_vandermonde_scale, ← mul_assoc, ← mul_pow]
  simp only [mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]
  rw [hM]
  exact (Complex.ofRealHom.map_det _).symm

theorem complexDescendingVandermonde_ofReal {n : ℕ} (s : Fin n → ℝ) :
    complexDescendingVandermonde (fun i => (s i : ℂ)) =
      ((Matrix.vandermonde (fun i => -s i)).det : ℂ) := by
  have hM : Matrix.vandermonde (fun i => -(s i : ℂ)) =
      (Matrix.vandermonde (fun i => -s i)).map Complex.ofRealHom := by
    ext i j
    simp [Matrix.vandermonde_apply]
  unfold complexDescendingVandermonde
  rw [hM]
  exact (Complex.ofRealHom.map_det _).symm

def complexPairingMatrix {n : ℕ} (z : Fin n → ℂ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Complex.exp (Complex.I * z i * (x j : ℂ))

theorem complexPairingMatrix_imaginary_det {n : ℕ} (s x : Fin n → ℝ) :
    (complexPairingMatrix (fun i => Complex.I * (s i : ℂ)) x).det =
      (WishartSpectralAndreief.expAlternant x s : ℂ) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.exp (-(x i * s j))
  have hM : complexPairingMatrix (fun i => Complex.I * (s i : ℂ)) x =
      A.transpose.map Complex.ofRealHom := by
    ext i j
    change Complex.exp (Complex.I * (Complex.I * (s i : ℂ)) * (x j : ℂ)) =
      (Real.exp (-(x j * s i)) : ℂ)
    simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    congr 1
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  rw [hM]
  calc
    (A.transpose.map Complex.ofRealHom).det = (A.transpose.det : ℂ) :=
      (Complex.ofRealHom.map_det _).symm
    _ = (WishartSpectralAndreief.expAlternant x s : ℂ) := by
      rw [Matrix.det_transpose]
      rfl

theorem differentiable_complexAngular_line {n : ℕ} (s : Fin n → ℝ) :
    Differentiable ℂ (fun w : ℂ => complexAngularVandermonde (fun i => w * (s i : ℂ))) := by
  unfold complexAngularVandermonde complexDescendingVandermonde
  simp only [Matrix.det_vandermonde]
  fun_prop

theorem differentiable_complexPairing_line_det {n : ℕ} (s x : Fin n → ℝ) :
    Differentiable ℂ (fun w : ℂ => (complexPairingMatrix (fun i => w * (s i : ℂ)) x).det) := by
  unfold complexPairingMatrix
  simp only [Matrix.det_apply, Matrix.of_apply]
  fun_prop

theorem complexAngularVandermonde_ofReal {n : ℕ} (s : Fin n → ℝ) :
    complexAngularVandermonde (fun i => (s i : ℂ)) = ISDE.Approximation.angularVandermonde s := by
  rw [complexAngularVandermonde, complexDescendingVandermonde_ofReal]
  rfl

theorem descendingVandermonde_eq_signed {n : ℕ} (x : Fin n → ℝ) :
    ISDE.Approximation.descendingVandermonde x = (-1 : ℝ) ^ degree n * vandermonde x := by
  have hM : Matrix.vandermonde (fun i => (x i : ℂ)) =
      (Matrix.vandermonde x).map Complex.ofRealHom := by
    ext i j
    simp [Matrix.vandermonde_apply]
  have h := det_vandermonde_scale (-1 : ℂ) (fun i => (x i : ℂ))
  have heq : (fun i => (-1 : ℂ) * (x i : ℂ)) = fun i => -(x i : ℂ) := by
    funext i
    ring
  rw [heq, hM] at h
  rw [show (Matrix.vandermonde (fun i => -(x i : ℂ))).det =
    ((Matrix.vandermonde (fun i => -x i)).det : ℂ) from
      complexDescendingVandermonde_ofReal x] at h
  have hdet : ((Matrix.vandermonde x).map Complex.ofRealHom).det =
      (vandermonde x : ℂ) := (Complex.ofRealHom.map_det _).symm
  rw [hdet] at h
  change (Matrix.vandermonde (fun i => -x i)).det = _
  exact_mod_cast h

def orbitalPrefixLaplace (n : ℕ) (b : Row (n + 1)) (s : Fin (n + 1) → ℝ) : ℝ :=
  ∫ p, Real.exp (-(∑ i, s i * prefixDiagonalVector n p i))
    ∂orbitalBetaPrefix (.finite thetaOne) n b

theorem finiteJointDiagonalLaplace_negative (n : ℕ) (b : Row (n + 1))
    (s : Fin (n + 1) → ℝ) :
    finiteJointDiagonalLaplace thetaOne n (n + 1) b le_rfl (fun i => -(s i : ℂ)) =
      (orbitalPrefixLaplace n b s : ℂ) := by
  unfold finiteJointDiagonalLaplace orbitalPrefixLaplace
  rw [← integral_complex_ofReal]
  congr 1
  funext p
  simp [finiteJointDiagonalIntegrand, prefixDiagonalVector,
    Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_neg_distrib]

theorem differentiable_orbitalPrefixLaplace_line (n : ℕ) (b : Row (n + 1))
    (s : Fin (n + 1) → ℝ) :
    Differentiable ℂ (fun w : ℂ =>
      finiteJointDiagonalLaplace thetaOne n (n + 1) b le_rfl
        (fun i => Complex.I * (w * (s i : ℂ)))) := by
  apply (differentiable_finiteJointDiagonalLaplace thetaOne n (n + 1) b le_rfl).comp
  fun_prop

private theorem laplace_cross_of_fourier_line (n : ℕ) (b : Row (n + 1))
    (s : Fin (n + 1) → ℝ)
    (hfourier : ∀ r : ℝ,
      complexAngularVandermonde (fun i => (r : ℂ) * (s i : ℂ)) *
          (descendingVandermonde b.val : ℂ) *
          finiteJointDiagonalLaplace thetaOne n (n + 1) b le_rfl
            (fun i => Complex.I * ((r : ℂ) * (s i : ℂ))) =
        unitaryOrbitalFactor (n + 1) *
          (complexPairingMatrix (fun i => (r : ℂ) * (s i : ℂ)) b.val).det) :
    (vandermonde s : ℂ) * (descendingVandermonde b.val : ℂ) *
        (orbitalPrefixLaplace n b s : ℂ) =
      unitaryOrbitalFactor (n + 1) * (WishartSpectralAndreief.expAlternant b.val s : ℂ) := by
  let F : ℂ → ℂ := fun w => complexAngularVandermonde (fun i => w * (s i : ℂ)) *
    (descendingVandermonde b.val : ℂ) *
      finiteJointDiagonalLaplace thetaOne n (n + 1) b le_rfl
        (fun i => Complex.I * (w * (s i : ℂ)))
  let G : ℂ → ℂ := fun w => unitaryOrbitalFactor (n + 1) *
    (complexPairingMatrix (fun i => w * (s i : ℂ)) b.val).det
  have hF : Differentiable ℂ F := by
    exact ((differentiable_complexAngular_line s).mul_const _).mul
      (differentiable_orbitalPrefixLaplace_line n b s)
  have hG : Differentiable ℂ G :=
    (differentiable_complexPairing_line_det s b.val).const_mul _
  have h := congrFun (differentiable_eq_of_eq_on_real_axis F G hF hG hfourier) Complex.I
  have harg : (fun i => Complex.I * (Complex.I * (s i : ℂ))) =
      fun i => -(s i : ℂ) := by
    funext i
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  simpa only [F, G, complexAngularVandermonde_imaginary, harg,
    finiteJointDiagonalLaplace_negative, complexPairingMatrix_imaginary_det] using h

private theorem prefixLaplace_eq_hciz_of_cross (n : ℕ) (b : Row (n + 1))
    (s : Fin (n + 1) → ℝ) (hb : Function.Injective b.val) (hs : Function.Injective s)
    (hcross : (vandermonde s : ℂ) * (descendingVandermonde b.val : ℂ) *
        (orbitalPrefixLaplace n b s : ℂ) =
      unitaryOrbitalFactor (n + 1) * (WishartSpectralAndreief.expAlternant b.val s : ℂ)) :
    orbitalPrefixLaplace n b s = WishartSpectralAndreief.hcizDeterminant b.val s := by
  have hr : vandermonde s * descendingVandermonde b.val * orbitalPrefixLaplace n b s =
      (∏ i : Fin (n + 1), (i.val.factorial : ℝ)) * WishartSpectralAndreief.expAlternant b.val s := by
    unfold unitaryOrbitalFactor at hcross
    exact_mod_cast hcross
  have hbV : vandermonde b.val ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hb
  have hsV : vandermonde s ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  rw [descendingVandermonde_eq_signed] at hr
  have hsign : (-1 : ℝ) ^ degree (n + 1) * (-1) ^ degree (n + 1) = 1 := by
    rw [← mul_pow]
    simp
  unfold WishartSpectralAndreief.hcizDeterminant WishartSpectralAndreief.hcizConstant
  apply (eq_div_iff (mul_ne_zero hbV hsV)).mpr
  have h := congrArg (fun z : ℝ => (-1 : ℝ) ^ degree (n + 1) * z) hr
  have hleft : (-1 : ℝ) ^ degree (n + 1) *
      (vandermonde s * ((-1) ^ degree (n + 1) * vandermonde b.val) *
        orbitalPrefixLaplace n b s) =
      orbitalPrefixLaplace n b s * (vandermonde b.val * vandermonde s) := by
    calc
      _ = ((-1 : ℝ) ^ degree (n + 1) * (-1) ^ degree (n + 1)) *
          (orbitalPrefixLaplace n b s * (vandermonde b.val * vandermonde s)) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hleft] at h
  simpa only [mul_assoc] using h

/-- The Fourier HCIZ identity extends along a genuine entire complex line. -/
theorem orbitalPrefixLaplace_eq_hcizDeterminant (n : ℕ) (b : Row (n + 1))
    (hb : StrictAnti b.val) (s : Fin (n + 1) → ℝ) (hs : Function.Injective s) :
    orbitalPrefixLaplace n b s = WishartSpectralAndreief.hcizDeterminant b.val s := by
  apply prefixLaplace_eq_hciz_of_cross n b s hb.injective hs
  apply laplace_cross_of_fourier_line n b s
  intro r
  have h := angularVandermonde_mul_orbitalTraceFourier n b hb (fun i => r * s i)
  have hAng : complexAngularVandermonde (fun i => (r : ℂ) * (s i : ℂ)) =
      angularVandermonde (fun i => r * s i) := by
    simpa only [Complex.ofReal_mul] using complexAngularVandermonde_ofReal (fun i => r * s i)
  rw [hAng]
  simpa only [orbitalTraceFourier, exponentialPairingMatrix, complexPairingMatrix,
    Complex.ofReal_mul] using h

theorem expAlternant_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (x s : Fin n → ℝ) :
    WishartSpectralAndreief.expAlternant (x ∘ σ) s =
      (Equiv.Perm.sign σ : ℝ) * WishartSpectralAndreief.expAlternant x s := by
  have hM : (Matrix.of fun i j : Fin n => Real.exp (-((x ∘ σ) i * s j))) =
      (Matrix.of fun i j : Fin n => Real.exp (-(x i * s j))).submatrix σ id := rfl
  unfold WishartSpectralAndreief.expAlternant
  rw [hM, Matrix.det_permute]

theorem vandermonde_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    vandermonde (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * vandermonde x := by
  have hM : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := rfl
  rw [vandermonde, hM, Matrix.det_permute]
  rfl

theorem hcizDeterminant_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (x s : Fin n → ℝ) :
    WishartSpectralAndreief.hcizDeterminant (x ∘ σ) s =
      WishartSpectralAndreief.hcizDeterminant x s := by
  have hsign : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ))
  unfold WishartSpectralAndreief.hcizDeterminant
  rw [expAlternant_permute, vandermonde_permute]
  field_simp

/-- The actual normalized-Haar orbit, tested against a real diagonal Laplace frequency. -/
def rowOrbitalLaplace {N : ℕ} (b : Row N) (s : Fin N → ℝ) : ℝ :=
  ∫ A : OV.MatrixModel.Hermitian N,
    Real.exp (-(∑ i, s i * OrbitalBetaRandomEntire.FiniteMatrix.realDiagonal A i))
      ∂OV.MatrixModel.matrixOrbitalKernel N (OrbitalBetaRandomEntire.toTuple b)

theorem rowOrbitalLaplace_eq_prefix (n : ℕ) (b : Row (n + 1))
    (s : Fin (n + 1) → ℝ) :
    rowOrbitalLaplace b s = orbitalPrefixLaplace n b s := by
  have hg : Continuous (fun p : OrbitalPrefix (n + 1) =>
      Real.exp (-(∑ i, s i * prefixDiagonalVector n p i))) := by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_apply i).comp (continuous_prefixDiagonalVector n))
  unfold rowOrbitalLaplace orbitalPrefixLaplace
  rw [← ISDE.matrixOrbitalKernel_map_matrixSpectralPrefix n b,
    integral_map (ISDE.measurable_matrixSpectralPrefix n).aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A => by
    dsimp only
    rw [ISDE.prefixDiagonalVector_matrixSpectralPrefix]

/-- HCIZ for an actual Haar orbit, with the paper's signed determinant constant. -/
theorem rowOrbitalLaplace_eq_hcizDeterminant (n : ℕ) (b : Row (n + 1))
    (hb : StrictAnti b.val) (s : Fin (n + 1) → ℝ) (hs : Function.Injective s) :
    rowOrbitalLaplace b s = WishartSpectralAndreief.hcizDeterminant b.val s := by
  rw [rowOrbitalLaplace_eq_prefix]
  exact orbitalPrefixLaplace_eq_hcizDeterminant n b hb s hs

/-- Reverse the increasing gateway coordinates into the native decreasing orbital row. -/
def reverseRow {N : ℕ} (x : Fin N → ℝ) (hx : Monotone x) : Row N :=
  ⟨fun i => x i.rev, fun _ _ hij => hx (Fin.rev_le_rev.mpr hij)⟩

theorem reverseRow_strictAnti {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    StrictAnti (reverseRow x hx.monotone).val := by
  intro i j hij
  exact hx (Fin.rev_lt_rev.mpr hij)

/-- The Haar-Laplace formula in the gateway's increasing-coordinate convention. -/
theorem rowOrbitalLaplace_reverse_eq_hcizDeterminant (n : ℕ)
    (x s : Fin (n + 1) → ℝ) (hx : StrictMono x) (hs : Function.Injective s) :
    rowOrbitalLaplace (reverseRow x hx.monotone) s =
      WishartSpectralAndreief.hcizDeterminant x s := by
  rw [rowOrbitalLaplace_eq_hcizDeterminant n _ (reverseRow_strictAnti hx) s hs]
  exact hcizDeterminant_permute Fin.revPerm x s

/-- The same formula for any positive gateway dimension. -/
theorem rowOrbitalLaplace_reverse_eq_hcizDeterminant_of_pos {N : ℕ} (hN : 0 < N)
    (x s : Fin N → ℝ) (hx : StrictMono x) (hs : Function.Injective s) :
    rowOrbitalLaplace (reverseRow x hx.monotone) s =
      WishartSpectralAndreief.hcizDeterminant x s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact rowOrbitalLaplace_reverse_eq_hcizDeterminant n x s hx hs

end

end LeanGateway.WishartOrbitalLaplace
