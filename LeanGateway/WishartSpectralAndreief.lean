module

public import LeanGateway.ContinuousDeterminant
public import LeanGateway.ChamberAndreief
public import LeanGateway.ScalarContinuous
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

@[expose] public section

namespace LeanGateway.WishartSpectralAndreief

open MeasureTheory Set
open scoped BigOperators NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- HCIZ normalization for increasing spectral coordinates and negative exponential rates. -/
def hcizConstant (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ degree n * ∏ j : Fin n, (j.val.factorial : ℝ)

/-- Rows are spectral coordinates; columns are increasing Laplace rates. -/
def expAlternant {n : ℕ} (x s : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => Real.exp (-(x i * s j))).det

/-- The normalized exponential alternant, with the signed HCIZ constant explicit. -/
def hcizDeterminant {n : ℕ} (x s : Fin n → ℝ) : ℝ :=
  hcizConstant n * expAlternant x s / (vandermonde x * vandermonde s)

/-- The scalar Riccati transform of the Laplace rates. -/
def mobiusRates {n : ℕ} (v : ℝ) (s : Fin n → ℝ) : Fin n → ℝ :=
  fun j => s j / (1 + v * s j)

/-- The product of the transition density and orbital determinant after cancellation.
This representative is defined at every collision configuration. -/
def cancelledIntegrand {n : ℕ} (β : ℝ) (u v : ℝ≥0)
    (x s : Fin n → ℝ) (y : CChamber n) : ℝ :=
  (hcizConstant n * ((u : ℝ) ^ degree n)⁻¹ / (vandermonde x * vandermonde s)) *
    ((Matrix.of fun i j : Fin n => affineGammaDensity β u v (x i) (y.val j)).det *
      expAlternant y.val s)

/-- Each pair difference acquires exactly the two scalar Riccati denominators. -/
theorem mobiusRates_sub {n : ℕ} (v : ℝ) (s : Fin n → ℝ)
    (hA : ∀ j, 1 + v * s j ≠ 0) (i j : Fin n) :
    mobiusRates v s j - mobiusRates v s i =
      (s j - s i) / ((1 + v * s i) * (1 + v * s j)) := by
  unfold mobiusRates
  have hA' (k : Fin n) : 1 + s k * v ≠ 0 := by simpa only [mul_comm] using hA k
  field_simp [hA i, hA j, hA' i, hA' j]
  ring

private theorem prod_pair_denominators {n : ℕ} (A : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, A i * A j) = ∏ i : Fin n, A i ^ (n - 1) := by
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, A i * A j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (fun a b : Fin n => A b) j i * (fun a b : Fin n => A b) i j from rfl,
    Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag]
  simp only [Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- Vandermonde under the scalar Riccati/Möbius transform. -/
theorem vandermonde_mobiusRates {n : ℕ} (v : ℝ) (s : Fin n → ℝ)
    (hA : ∀ j, 1 + v * s j ≠ 0) :
    vandermonde (mobiusRates v s) =
      vandermonde s / ∏ j : Fin n, (1 + v * s j) ^ (n - 1) := by
  rw [vandermonde, Matrix.det_vandermonde]
  simp_rw [mobiusRates_sub v s hA, Finset.prod_div_distrib]
  rw [prod_pair_denominators, vandermonde, Matrix.det_vandermonde]

theorem mobiusRates_strictMono {n : ℕ} {v : ℝ} (hv : 0 ≤ v)
    {s : Fin n → ℝ} (hs : StrictMono s) (hs0 : ∀ j, 0 ≤ s j) :
    StrictMono (mobiusRates v s) := by
  have hpos (j : Fin n) : 0 < 1 + v * s j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv (hs0 j))
  intro i j hij
  apply sub_pos.mp
  rw [mobiusRates_sub v s (fun j => (hpos j).ne') ]
  exact div_pos (sub_pos.mpr (hs hij)) (mul_pos (hpos i) (hpos j))

private theorem integrable_affineGammaDensity_exp {β : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    IntegrableOn (fun y => affineGammaDensity β u v x y * Real.exp (-(s * y))) (Ioi 0) := by
  apply (integrableOn_affineGammaDensity hβ u hv hx).mono'
    (((measurable_affineGammaDensity β u v x).mul
      (measurable_id.const_mul s |>.neg.exp)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hq := affineGammaDensity_nonneg hβ u v hx y
  change ‖affineGammaDensity β u v x y * Real.exp (-(s * y))‖ ≤ affineGammaDensity β u v x y
  rw [Real.norm_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hq
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hy.le)))

private theorem affine_exp_andreiefIntegrand {n : ℕ} (β : ℝ) (u v : ℝ≥0)
    (x s y : Fin n → ℝ) :
    ExactSolIPS.andreiefIntegrand (fun i z => affineGammaDensity β u v (x i) z)
      (fun j z => Real.exp (-(s j * z))) y =
      (Matrix.of fun i j : Fin n => affineGammaDensity β u v (x i) (y j)).det * expAlternant y s := by
  unfold ExactSolIPS.andreiefIntegrand expAlternant
  congr 1
  rw [show (Matrix.of fun i j : Fin n => Real.exp (-(s i * y j))) =
    (Matrix.of fun i j : Fin n => Real.exp (-(y i * s j))).transpose by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; rw [mul_comm], Matrix.det_transpose]

/-- Exact ordered Andréief contraction before collecting the Möbius Vandermonde. -/
theorem cancelledIntegrand_integral_raw {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) (x s : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∀ j, 0 ≤ s j) :
    Integrable (cancelledIntegrand β u v x s) (chamberVolume n) ∧
      (∫ y, cancelledIntegrand β u v x s y ∂chamberVolume n) =
        (hcizConstant n * ((u : ℝ) ^ degree n)⁻¹ / (vandermonde x * vandermonde s)) *
          ((∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-β)) *
            expAlternant (fun i => (u : ℝ) * x i) (mobiusRates v s)) := by
  have hfg (i j : Fin n) : IntegrableOn
      (fun z => affineGammaDensity β u v (x i) z * Real.exp (-(s j * z))) (Ioi 0) :=
    integrable_affineGammaDensity_exp hβ u hv (hx i) (hs j)
  have ha := chamber_andreief (fun i z => affineGammaDensity β u v (x i) z)
    (fun j z => Real.exp (-(s j * z))) hfg
  simp only [affine_exp_andreiefIntegrand] at ha
  constructor
  · exact ha.1.const_mul _
  · simp only [cancelledIntegrand, integral_const_mul]
    rw [ha.2]
    congr 1
    have hentry (i j : Fin n) :
        (∫ z in Ioi (0 : ℝ), affineGammaDensity β u v (x i) z * Real.exp (-(s j * z))) =
          (1 + (v : ℝ) * s j) ^ (-β) *
            Real.exp (-((u : ℝ) * x i * mobiusRates v s j)) := by
      rw [integral_affineGammaDensity_laplace hβ u hv (hx i) (hs j)]
      have hA : 0 < 1 + (v : ℝ) * s j :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg v.coe_nonneg (hs j))
      rw [mul_comm (s j) (v : ℝ), one_div, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
      congr 2
      unfold mobiusRates
      ring
    simp_rw [hentry]
    rw [Matrix.det_mul_row]
    rfl

/-- Every rate denominator occurs `n-1` times in the Möbius Vandermonde. -/
theorem shape_prefactor_mul {n : ℕ} (β : ℝ) (A : Fin n → ℝ) (hA : ∀ j, 0 < A j) :
    (∏ j : Fin n, A j ^ (-(β + (n : ℝ) - 1))) *
      (∏ j : Fin n, A j ^ (n - 1)) = ∏ j : Fin n, A j ^ (-β) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt j.isLt)
  rw [← Real.rpow_natCast (A j) (n - 1), ← Real.rpow_add (hA j)]
  congr 1
  rw [Nat.cast_sub hn]
  push_cast
  ring

/-- The orbital exponential determinant contracts exactly to the Wishart affine transform.
The exponent is the matrix shape `β+n-1`, with the signed HCIZ constant unchanged. -/
theorem cancelledIntegrand_integral {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x s : Fin n → ℝ)
    (hx : StrictMono x) (hs : StrictMono s) (hx0 : ∀ i, 0 ≤ x i) (hs0 : ∀ j, 0 ≤ s j) :
    Integrable (cancelledIntegrand β u v x s) (chamberVolume n) ∧
      (∫ y, cancelledIntegrand β u v x s y ∂chamberVolume n) =
        (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
          hcizDeterminant (fun i => (u : ℝ) * x i) (mobiusRates v s) := by
  have hraw := cancelledIntegrand_integral_raw hβ u hv x s hx0 hs0
  refine ⟨hraw.1, hraw.2.trans ?_⟩
  have hA (j : Fin n) : 0 < 1 + (v : ℝ) * s j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg v.coe_nonneg (hs0 j))
  have hxne := vandermonde_ne_zero hx
  have hsne := vandermonde_ne_zero hs
  have hune : (u : ℝ) ^ degree n ≠ 0 := pow_ne_zero _ (show (u : ℝ) ≠ 0 from (show (0 : ℝ) < u from hu).ne')
  have hprod : (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (n - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hA j).ne'
  have hpref := shape_prefactor_mul β (fun j => 1 + (v : ℝ) * s j) hA
  rw [hcizDeterminant, vandermonde_mul, vandermonde_mobiusRates _ _ (fun j => (hA j).ne')]
  field_simp [hune, hxne, hsne, hprod]
  linear_combination -(hcizConstant n * expAlternant (fun i => (u : ℝ) * x i) (mobiusRates v s)) * hpref

/-- The exponential alternant vanishes whenever the spectral Vandermonde does. -/
theorem expAlternant_eq_zero_of_vandermonde_eq_zero {n : ℕ} (y s : Fin n → ℝ)
    (hy : vandermonde y = 0) : expAlternant y s = 0 := by
  change (Matrix.vandermonde y).det = 0 at hy
  obtain ⟨i, j, he, hij⟩ := Matrix.det_vandermonde_eq_zero_iff.mp hy
  unfold expAlternant
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp only [Matrix.of_apply, he]

/-- Cancellation agrees with the actual product even at collision targets. -/
theorem cancelledIntegrand_eq_density_mul_hciz {n : ℕ} (β : ℝ) (u v : ℝ≥0)
    (x : CChamber n) (s : Fin n → ℝ) (y : CChamber n) :
    cancelledIntegrand β u v x.val s y =
      continuousDetDensity β u v x y * hcizDeterminant y.val s := by
  by_cases hy : vandermonde y.val = 0
  · have he := expAlternant_eq_zero_of_vandermonde_eq_zero y.val s hy
    simp [cancelledIntegrand, continuousDetDensity, hcizDeterminant, he, hy]
  · unfold cancelledIntegrand continuousDetDensity hcizDeterminant
    field_simp [hy]

/-- The contraction stated using the exact continuous determinant density. -/
theorem continuousDetDensity_hciz_integral {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x)
    (s : Fin n → ℝ) (hs : StrictMono s) (hs0 : ∀ j, 0 ≤ s j) :
    Integrable (fun y => continuousDetDensity β u v x y * hcizDeterminant y.val s)
        (chamberVolume n) ∧
      (∫ y, continuousDetDensity β u v x y * hcizDeterminant y.val s ∂chamberVolume n) =
        (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
          hcizDeterminant (fun i => (u : ℝ) * x.val i) (mobiusRates v s) := by
  have hh := cancelledIntegrand_integral hβ hu hv x.val s hx hs x.property.2 hs0
  have he : cancelledIntegrand β u v x.val s =
      fun y => continuousDetDensity β u v x y * hcizDeterminant y.val s :=
    funext fun y => cancelledIntegrand_eq_density_mul_hciz β u v x s y
  rw [he] at hh
  exact hh

/-- The identified continuous kernel has the orbital determinant transform. -/
theorem continuousAffine_hciz_integral {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x)
    (s : Fin n → ℝ) (hs : StrictMono s) (hs0 : ∀ j, 0 ≤ s j) :
    (∫ y, hcizDeterminant y.val s ∂continuousAffine n β u v x) =
      (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
        hcizDeterminant (fun i => (u : ℝ) * x.val i) (mobiusRates v s) := by
  rw [continuousAffine_hasContinuousDetDensity hβ hu hv x hx]
  have hMeas : Measurable (continuousDetDensity β u v x) := by
    have heq := funext fun y => poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx
    rw [← heq]
    exact measurable_const.mul ((measurable_poissonGammaDensity β _).comp (continuous_dilate _).measurable)
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun y => ENNReal.ofReal (continuousDetDensity β u v x y))
    (ENNReal.measurable_ofReal.comp hMeas) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (continuousDetDensity_nonneg hβ hu hv x _ hx), smul_eq_mul]
  exact (continuousDetDensity_hciz_integral hβ hu hv x hx s hs hs0).2

/-- Scaling the spectrum or the rates gives the same normalized orbital determinant. -/
theorem hcizDeterminant_scale {n : ℕ} (u : ℝ) (x s : Fin n → ℝ) :
    hcizDeterminant (fun i => u * x i) s = hcizDeterminant x (fun j => u * s j) := by
  have he : expAlternant (fun i => u * x i) s = expAlternant x (fun j => u * s j) := by
    unfold expAlternant
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    congr 2
    ring
  unfold hcizDeterminant
  rw [he, vandermonde_mul, vandermonde_mul]
  congr 1
  ring

/-- The orbital determinant test is integrable for the actual continuous kernel. -/
theorem integrable_hciz_continuousAffine {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x)
    (s : Fin n → ℝ) (hs : StrictMono s) (hs0 : ∀ j, 0 ≤ s j) :
    Integrable (fun y => hcizDeterminant y.val s) (continuousAffine n β u v x) := by
  rw [continuousAffine_hasContinuousDetDensity hβ hu hv x hx]
  have hMeas : Measurable (continuousDetDensity β u v x) := by
    have heq := funext fun y => poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx
    rw [← heq]
    exact measurable_const.mul ((measurable_poissonGammaDensity β _).comp (continuous_dilate _).measurable)
  rw [integrable_withDensity_iff
    (f := fun y => ENNReal.ofReal (continuousDetDensity β u v x y))
    (ENNReal.measurable_ofReal.comp hMeas) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (continuousDetDensity_nonneg hβ hu hv x _ hx)]
  convert (continuousDetDensity_hciz_integral hβ hu hv x hx s hs hs0).1 using 1
  funext y
  exact mul_comm _ _

/-- Equivalent form with the affine scaling placed in the transformed rates. -/
theorem continuousAffine_hciz_integral_rates {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x)
    (s : Fin n → ℝ) (hs : StrictMono s) (hs0 : ∀ j, 0 ≤ s j) :
    (∫ y, hcizDeterminant y.val s ∂continuousAffine n β u v x) =
      (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
        hcizDeterminant x.val (fun j => (u : ℝ) * mobiusRates v s j) := by
  rw [continuousAffine_hciz_integral hβ hu hv x hx s hs hs0, hcizDeterminant_scale]

/-- Injective rates may be listed in any order. -/
theorem cancelledIntegrand_integral_injectiveRates {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x s : Fin n → ℝ)
    (hx : StrictMono x) (hs : Function.Injective s) (hx0 : ∀ i, 0 ≤ x i) (hs0 : ∀ j, 0 ≤ s j) :
    Integrable (cancelledIntegrand β u v x s) (chamberVolume n) ∧
      (∫ y, cancelledIntegrand β u v x s y ∂chamberVolume n) =
        (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
          hcizDeterminant (fun i => (u : ℝ) * x i) (mobiusRates v s) := by
  have hraw := cancelledIntegrand_integral_raw hβ u hv x s hx0 hs0
  refine ⟨hraw.1, hraw.2.trans ?_⟩
  have hA (j : Fin n) : 0 < 1 + (v : ℝ) * s j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg v.coe_nonneg (hs0 j))
  have hxne := vandermonde_ne_zero hx
  have hsne : vandermonde s ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  have hune : (u : ℝ) ^ degree n ≠ 0 := pow_ne_zero _ (show (u : ℝ) ≠ 0 from (show (0 : ℝ) < u from hu).ne')
  have hprod : (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (n - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hA j).ne'
  have hpref := shape_prefactor_mul β (fun j => 1 + (v : ℝ) * s j) hA
  rw [hcizDeterminant, vandermonde_mul, vandermonde_mobiusRates _ _ (fun j => (hA j).ne')]
  field_simp [hune, hxne, hsne, hprod]
  linear_combination -(hcizConstant n * expAlternant (fun i => (u : ℝ) * x i) (mobiusRates v s)) * hpref

theorem continuousDetDensity_hciz_integral_injectiveRates {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x)
    (s : Fin n → ℝ) (hs : Function.Injective s) (hs0 : ∀ j, 0 ≤ s j) :
    Integrable (fun y => continuousDetDensity β u v x y * hcizDeterminant y.val s)
        (chamberVolume n) ∧
      (∫ y, continuousDetDensity β u v x y * hcizDeterminant y.val s ∂chamberVolume n) =
        (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
          hcizDeterminant (fun i => (u : ℝ) * x.val i) (mobiusRates v s) := by
  have hh := cancelledIntegrand_integral_injectiveRates hβ hu hv x.val s hx hs x.property.2 hs0
  have he : cancelledIntegrand β u v x.val s =
      fun y => continuousDetDensity β u v x y * hcizDeterminant y.val s :=
    funext fun y => cancelledIntegrand_eq_density_mul_hciz β u v x s y
  rw [he] at hh
  exact hh

theorem continuousAffine_hciz_integral_injectiveRates {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x)
    (s : Fin n → ℝ) (hs : Function.Injective s) (hs0 : ∀ j, 0 ≤ s j) :
    (∫ y, hcizDeterminant y.val s ∂continuousAffine n β u v x) =
      (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
        hcizDeterminant (fun i => (u : ℝ) * x.val i) (mobiusRates v s) := by
  rw [continuousAffine_hasContinuousDetDensity hβ hu hv x hx]
  have hMeas : Measurable (continuousDetDensity β u v x) := by
    have heq := funext fun y => poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx
    rw [← heq]
    exact measurable_const.mul ((measurable_poissonGammaDensity β _).comp (continuous_dilate _).measurable)
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun y => ENNReal.ofReal (continuousDetDensity β u v x y))
    (ENNReal.measurable_ofReal.comp hMeas) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (continuousDetDensity_nonneg hβ hu hv x _ hx), smul_eq_mul]
  exact (continuousDetDensity_hciz_integral_injectiveRates hβ hu hv x hx s hs hs0).2

end
end LeanGateway.WishartSpectralAndreief
