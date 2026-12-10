module

public import LeanGateway.PGF
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LeanGateway

theorem binomialMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a k : ℕ) :
    0 ≤ binomialMass p a k := by
  unfold binomialMass
  split_ifs <;> positivity

theorem negativeBinomialMass_nonneg {β d : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (m : ℕ) :
    0 ≤ negativeBinomialMass β d m := by
  unfold negativeBinomialMass
  have := Real.Gamma_pos_of_pos hβ
  have := Real.Gamma_pos_of_pos (show 0 < β + (m : ℝ) by positivity)
  positivity

theorem affineDiscreteMass_nonneg {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : (u : ℝ) ≤ 1 + (d : ℝ)) (a b : ℕ) :
    0 ≤ affineDiscreteMass β u d a b := by
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (binomialMass_nonneg (by positivity)
    ((div_le_one (by positivity)).mpr hu) a k)
    (negativeBinomialMass_nonneg (by positivity) d.coe_nonneg _)

/-- The finite binomial generating identity, including the endpoint thinning probabilities. -/
theorem sum_binomialMass_mul_pow (p z : ℝ) (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), binomialMass p a k * z ^ k) =
      (1 - p + p * z) ^ a := by
  rw [show 1 - p + p * z = p * z + (1 - p) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [binomialMass, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), mul_pow]
  ring

theorem sum_binomialMass (p : ℝ) (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), binomialMass p a k) = 1 := by
  simpa using sum_binomialMass_mul_pow p 1 a

/-- Padding the finite thinning convolution by zeros removes the target-dependent cutoff. -/
theorem affineDiscreteMass_eq_sum_range (β : ℝ) (u d : ℝ≥0) (a b : ℕ) :
    affineDiscreteMass β u d a b =
      ∑ k ∈ Finset.range (a + 1),
        if k ≤ b then binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k *
          negativeBinomialMass (β + (k : ℝ)) d (b - k) else 0 := by
  unfold affineDiscreteMass
  calc
    _ = ∑ k ∈ Finset.range (min a b + 1),
        if k ≤ b then binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k *
          negativeBinomialMass (β + (k : ℝ)) d (b - k) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left (by have := Finset.mem_range.mp hk; omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hk'
      rw [ite_eq_right (by
        have h := Finset.mem_range.mp hk
        have h' : ¬k < min a b + 1 := by simpa using hk'
        omega)]

private theorem hasSum_shift_mul_pow {f : ℕ → ℝ} {v z : ℝ}
    (h : HasSum (fun m => f m * z ^ m) v) (k : ℕ) :
    HasSum (fun b => if k ≤ b then f (b - k) * z ^ b else 0) (z ^ k * v) := by
  have ht : HasSum
      (fun m => if k ≤ m + k then f (m + k - k) * z ^ (m + k) else 0)
      (z ^ k * v) := by
    simpa [pow_add, mul_left_comm, mul_comm, mul_assoc] using h.mul_left (z ^ k)
  have hs := HasSum.sum_range_add
    (f := fun b => if k ≤ b then f (b - k) * z ^ b else 0) (k := k) ht
  have hz : (∑ b ∈ Finset.range k, if k ≤ b then f (b - k) * z ^ b else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right (by have := Finset.mem_range.mp hb; omega)
  simpa only [hz, zero_add] using hs

/-- The finite thinning convolution transports negative-binomial generating functions. -/
theorem hasSum_affineDiscreteMass_of_hasSum (β : ℝ) (u d : ℝ≥0) (a : ℕ) (z : ℝ)
    (F : ℝ → ℝ)
    (hF : ∀ k ∈ Finset.range (a + 1),
      HasSum (fun m => negativeBinomialMass (β + (k : ℝ)) d m * z ^ m)
        (F (β + (k : ℝ)))) :
    HasSum (fun b => affineDiscreteMass β u d a b * z ^ b)
      (∑ k ∈ Finset.range (a + 1),
        binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k * z ^ k * F (β + (k : ℝ))) := by
  have h := hasSum_sum (s := Finset.range (a + 1))
    (fun k hk => (hasSum_shift_mul_pow (hF k hk) k).mul_left
      (binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k))
  simp only [← mul_assoc] at h
  convert h using 1
  funext b
  rw [affineDiscreteMass_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp_all [mul_assoc]

theorem sum_binomialMass_rpow (β p z A : ℝ) (hA : 0 < A) (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), binomialMass p a k * z ^ k *
      A ^ (-(β + (k : ℝ)))) =
      A ^ (-β) * (1 - p + p * z / A) ^ a := by
  calc
    _ = A ^ (-β) * ∑ k ∈ Finset.range (a + 1),
        binomialMass p a k * (z / A) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [neg_add, Real.rpow_add hA]
      simp only [Real.rpow_neg hA.le, Real.rpow_natCast, div_pow]
      ring
    _ = _ := by rw [sum_binomialMass_mul_pow]; congr 2; ring

theorem hasSum_affineDiscreteMass_of_negativeBinomial (β : ℝ) (u d : ℝ≥0)
    (a : ℕ) (z : ℝ) (hA : 0 < 1 + (d : ℝ) * (1 - z))
    (hNB : ∀ k ∈ Finset.range (a + 1),
      HasSum (fun m => negativeBinomialMass (β + (k : ℝ)) d m * z ^ m)
        ((1 + (d : ℝ) * (1 - z)) ^ (-(β + (k : ℝ))))) :
    HasSum (fun b => affineDiscreteMass β u d a b * z ^ b)
      ((1 + (d : ℝ) * (1 - z)) ^ (-β) *
        (1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z))) ^ a) := by
  have h := hasSum_affineDiscreteMass_of_hasSum β u d a z
    (fun q => (1 + (d : ℝ) * (1 - z)) ^ (-q)) hNB
  rw [sum_binomialMass_rpow β _ z _ hA] at h
  have hbase : 1 - (u : ℝ) / (1 + (d : ℝ)) +
      (u : ℝ) / (1 + (d : ℝ)) * z / (1 + (d : ℝ) * (1 - z)) =
      1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z)) := by
    field_simp [hA.ne', show (1 : ℝ) + (d : ℝ) ≠ 0 by positivity]
    ring
  simpa only [hbase] using h

@[simp] theorem negativeBinomialMass_zero_scale {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    negativeBinomialMass β 0 m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [negativeBinomialMass, (Real.Gamma_pos_of_pos hβ).ne']
  | succ m => simp [negativeBinomialMass]

@[simp] theorem binomialMass_one (a k : ℕ) :
    binomialMass 1 a k = if k = a then 1 else 0 := by
  by_cases hEq : k = a
  · subst k; simp [binomialMass]
  · rw [ite_eq_right hEq]
    unfold binomialMass
    by_cases hka : k ≤ a
    · have : a - k ≠ 0 := by omega
      simp [hka, this]
    · simp [hka]

@[simp] theorem affineDiscreteMass_identity {β : ℝ} (hβ : 0 < β) (a b : ℕ) :
    affineDiscreteMass β 1 0 a b = if b = a then 1 else 0 := by
  rw [affineDiscreteMass_eq_sum_range]
  simp only [NNReal.coe_one, NNReal.coe_zero, add_zero, div_one, binomialMass_one]
  rw [Finset.sum_eq_single a]
  · rw [negativeBinomialMass_zero_scale (by positivity)]
    split_ifs <;> simp_all
    omega
  · intro k hk hka
    simp [hka]
  · simp

theorem gamma_factorial_ratio_eq_choose {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Real.Gamma (β + (m : ℝ)) / (Real.Gamma β * (m.factorial : ℝ)) =
      Ring.choose (β + (m : ℝ) - 1) m := by
  rw [← div_div, gamma_ratio_eq_eval_ascPochhammer hβ, ← Ring.multichoose_eq]
  apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero m)).mpr
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β m
  simpa only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, mul_comm] using h.symm

/-- Negative-binomial probability generating function, including `d = 0` and `z = 1`. -/
theorem hasSum_negativeBinomialMass_mul_pow {β d z : ℝ} (hβ : 0 < β)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasSum (fun m => negativeBinomialMass β d m * z ^ m)
      ((1 + d * (1 - z)) ^ (-β)) := by
  have hd1 : 0 < 1 + d := by positivity
  have hr0 : 0 ≤ d * z / (1 + d) := by positivity
  have hr1 : d * z / (1 + d) < 1 := by
    apply (div_lt_one hd1).mpr
    nlinarith
  have hr : d * z / (1 + d) ∈ Metric.eball (0 : ℝ) 1 := by
    change edist (d * z / (1 + d)) 0 < 1
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    exact ENNReal.ofReal_lt_one.mpr hr1
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum hr
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have hh := h.mul_left ((1 + d) ^ (-β))
  convert hh using 1
  · funext m
    rw [negativeBinomialMass, gamma_factorial_ratio_eq_choose hβ,
      Real.rpow_add hd1, Real.rpow_natCast, Real.rpow_neg hd1.le, div_pow, mul_pow]
    ring
  · have hrpos : 0 < 1 - d * z / (1 + d) := by linarith
    rw [one_div, ← Real.rpow_neg hrpos.le, ← Real.mul_rpow hd1.le hrpos.le]
    congr 1
    field_simp
    ring

theorem hasSum_negativeBinomialMass {β d : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) :
    HasSum (negativeBinomialMass β d) 1 := by
  simpa using hasSum_negativeBinomialMass_mul_pow hβ hd (z := 1) (by norm_num) le_rfl

/-- The affine discrete transition has the scalar generating function in the paper. -/
theorem hasSum_affineDiscreteMass_mul_pow {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (a : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasSum (fun b => affineDiscreteMass β u d a b * z ^ b)
      ((1 + (d : ℝ) * (1 - z)) ^ (-β) *
        (1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z))) ^ a) := by
  apply hasSum_affineDiscreteMass_of_negativeBinomial β u d a z (by positivity)
  intro k hk
  exact hasSum_negativeBinomialMass_mul_pow (by positivity) d.coe_nonneg hz hz'

/-- Row normalization of the scalar affine discrete transition. -/
theorem hasSum_affineDiscreteMass {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0) (a : ℕ) :
    HasSum (affineDiscreteMass β u d a) 1 := by
  simpa using hasSum_affineDiscreteMass_mul_pow hβ u d a (z := 1) (by norm_num) le_rfl

/-- The discrete time-one kernel is the gamma–Poisson negative-binomial law. -/
theorem affineDiscreteMass_one_one {β : ℝ} (hβ : 0 < β) (n m : ℕ) :
    affineDiscreteMass β 1 1 n m = negativeBinomialMass (β + (n : ℝ)) 1 m := by
  have heq := eq_of_tsum_mul_pow_eq
    (hasSum_affineDiscreteMass hβ 1 1 n).summable
    (hasSum_negativeBinomialMass (show 0 < β + (n : ℝ) by positivity) (show (0 : ℝ) ≤ 1 by norm_num)).summable
    (fun z hz => ?_)
  · exact congrFun heq m
  rw [(hasSum_affineDiscreteMass_mul_pow hβ 1 1 n hz.1.le hz.2.le).tsum_eq,
    (hasSum_negativeBinomialMass_mul_pow (show 0 < β + (n : ℝ) by positivity)
      (show (0 : ℝ) ≤ 1 by norm_num) hz.1.le hz.2.le).tsum_eq]
  simp only [NNReal.coe_one, one_mul]
  have hA : 0 < 1 + (1 - z) := by linarith [hz.2]
  have hb : 1 - (1 - z) / (1 + (1 - z)) = (1 + (1 - z))⁻¹ := by
    field_simp
    ring
  rw [hb, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hA.le, ← Real.rpow_add hA]
  congr 1
  ring

theorem summable_affineDiscreteMass_comp {β : ℝ} (hβ : 0 < β)
    (u₁ d₁ u₂ d₂ : ℝ≥0) (h₁ : (u₁ : ℝ) ≤ 1 + (d₁ : ℝ))
    (h₂ : (u₂ : ℝ) ≤ 1 + (d₂ : ℝ)) (a : ℕ) :
    Summable (fun p : ℕ × ℕ =>
      affineDiscreteMass β u₁ d₁ a p.1 * affineDiscreteMass β u₂ d₂ p.1 p.2) := by
  apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
    affineDiscreteMass β u₁ d₁ a p.1 * affineDiscreteMass β u₂ d₂ p.1 p.2)
    (fun p => mul_nonneg
    (affineDiscreteMass_nonneg hβ u₁ d₁ h₁ a p.1)
    (affineDiscreteMass_nonneg hβ u₂ d₂ h₂ p.1 p.2))).mpr
  constructor
  · intro k
    exact (hasSum_affineDiscreteMass hβ u₂ d₂ k).summable.mul_left
      (affineDiscreteMass β u₁ d₁ a k)
  · simp only [tsum_mul_left]
    convert (hasSum_affineDiscreteMass hβ u₁ d₁ a).summable using 1
    funext k
    rw [(hasSum_affineDiscreteMass hβ u₂ d₂ k).tsum_eq, mul_one]

private theorem discretePGF_base_mem_Icc (u d : ℝ≥0)
    (hu : (u : ℝ) ≤ 1 + (d : ℝ)) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ 1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z)) ∧
      1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z)) ≤ 1 := by
  have hA : 0 < 1 + (d : ℝ) * (1 - z) := by positivity
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one hA).mpr
    have hm := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz')
    nlinarith
  · have : 0 ≤ (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z)) := by positivity
    linarith

/-- The iterated scalar transition has the generating function obtained by affine substitution. -/
theorem tsum_affineDiscreteMass_comp_mul_pow {β : ℝ} (hβ : 0 < β)
    (u₁ d₁ u₂ d₂ : ℝ≥0) (h₁ : (u₁ : ℝ) ≤ 1 + (d₁ : ℝ))
    (h₂ : (u₂ : ℝ) ≤ 1 + (d₂ : ℝ)) (a : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑' b, (∑' k, affineDiscreteMass β u₁ d₁ a k *
      affineDiscreteMass β u₂ d₂ k b) * z ^ b) =
      (1 + (d₂ : ℝ) * (1 - z)) ^ (-β) *
      ((1 + (d₁ : ℝ) * ((u₂ : ℝ) * (1 - z) / (1 + (d₂ : ℝ) * (1 - z)))) ^ (-β) *
        (1 - (u₁ : ℝ) * ((u₂ : ℝ) * (1 - z) / (1 + (d₂ : ℝ) * (1 - z))) /
          (1 + (d₁ : ℝ) * ((u₂ : ℝ) * (1 - z) / (1 + (d₂ : ℝ) * (1 - z))))) ^ a) := by
  have hp := summable_affineDiscreteMass_comp hβ u₁ d₁ u₂ d₂ h₁ h₂ a
  have hpz : Summable (Function.uncurry fun k b =>
      affineDiscreteMass β u₁ d₁ a k * affineDiscreteMass β u₂ d₂ k b * z ^ b) := by
    apply hp.of_nonneg_of_le
    · intro p
      exact mul_nonneg (mul_nonneg (affineDiscreteMass_nonneg hβ u₁ d₁ h₁ _ _)
        (affineDiscreteMass_nonneg hβ u₂ d₂ h₂ _ _)) (pow_nonneg hz _)
    · intro p
      exact mul_le_of_le_one_right (mul_nonneg (affineDiscreteMass_nonneg hβ u₁ d₁ h₁ _ _)
        (affineDiscreteMass_nonneg hβ u₂ d₂ h₂ _ _)) (pow_le_one₀ hz hz')
  let w := 1 - (u₂ : ℝ) * (1 - z) / (1 + (d₂ : ℝ) * (1 - z))
  have hw := discretePGF_base_mem_Icc u₂ d₂ h₂ hz hz'
  calc
    _ = ∑' b, ∑' k, affineDiscreteMass β u₁ d₁ a k *
        affineDiscreteMass β u₂ d₂ k b * z ^ b := by
      congr 1; funext b; exact (tsum_mul_right).symm
    _ = ∑' k, ∑' b, affineDiscreteMass β u₁ d₁ a k *
        affineDiscreteMass β u₂ d₂ k b * z ^ b := hpz.tsum_comm
    _ = (1 + (d₂ : ℝ) * (1 - z)) ^ (-β) *
        (∑' k, affineDiscreteMass β u₁ d₁ a k * w ^ k) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [show (fun b => affineDiscreteMass β u₁ d₁ a k *
          affineDiscreteMass β u₂ d₂ k b * z ^ b) =
          (fun b => affineDiscreteMass β u₁ d₁ a k *
            (affineDiscreteMass β u₂ d₂ k b * z ^ b)) by funext b; ring,
        tsum_mul_left, (hasSum_affineDiscreteMass_mul_pow hβ u₂ d₂ k hz hz').tsum_eq]
      ring
    _ = _ := by
      rw [(hasSum_affineDiscreteMass_mul_pow hβ u₁ d₁ a hw.1 hw.2).tsum_eq]
      simp only [sub_sub_cancel]

/-- Composition law of the scalar affine discrete kernels. -/
theorem affineDiscreteMass_comp {β : ℝ} (hβ : 0 < β)
    (u₁ d₁ u₂ d₂ : ℝ≥0) (h₁ : (u₁ : ℝ) ≤ 1 + (d₁ : ℝ))
    (h₂ : (u₂ : ℝ) ≤ 1 + (d₂ : ℝ)) (a b : ℕ) :
    (∑' k, affineDiscreteMass β u₁ d₁ a k * affineDiscreteMass β u₂ d₂ k b) =
      affineDiscreteMass β (u₂ * u₁) (d₂ + u₂ * d₁) a b := by
  have hp := summable_affineDiscreteMass_comp hβ u₁ d₁ u₂ d₂ h₁ h₂ a
  have heq := eq_of_tsum_mul_pow_eq hp.prod_symm.prod
    (hasSum_affineDiscreteMass hβ (u₂ * u₁) (d₂ + u₂ * d₁) a).summable
    (fun z hz => ?_)
  · exact congrFun heq b
  change (∑' n, (∑' k, affineDiscreteMass β u₁ d₁ a k * affineDiscreteMass β u₂ d₂ k n) * z ^ n) =
    ∑' n, affineDiscreteMass β (u₂ * u₁) (d₂ + u₂ * d₁) a n * z ^ n
  rw [tsum_affineDiscreteMass_comp_mul_pow hβ u₁ d₁ u₂ d₂ h₁ h₂ a hz.1.le hz.2.le,
    (hasSum_affineDiscreteMass_mul_pow hβ (u₂ * u₁) (d₂ + u₂ * d₁) a hz.1.le hz.2.le).tsum_eq]
  simp only [NNReal.coe_add, NNReal.coe_mul]
  have hzz : 0 ≤ 1 - z := by linarith [hz.2]
  have hA₂ : 0 < 1 + (d₂ : ℝ) * (1 - z) := by positivity
  have hA₁ : 0 < 1 + (d₁ : ℝ) * ((u₂ : ℝ) * (1 - z) / (1 + (d₂ : ℝ) * (1 - z))) := by
    positivity
  have hA : (1 + (d₂ : ℝ) * (1 - z)) *
      (1 + (d₁ : ℝ) * ((u₂ : ℝ) * (1 - z) / (1 + (d₂ : ℝ) * (1 - z)))) =
      1 + ((d₂ : ℝ) + (u₂ : ℝ) * (d₁ : ℝ)) * (1 - z) := by
    field_simp
    ring
  rw [← mul_assoc, ← Real.mul_rpow hA₂.le hA₁.le, hA]
  congr 2
  rw [← hA, div_mul_eq_div_div]
  ring

theorem summable_poissonMass_affineDiscreteMass {β rate : ℝ} (hβ : 0 < β) (hrate : 0 ≤ rate)
    (u d : ℝ≥0) (hu : (u : ℝ) ≤ 1 + (d : ℝ)) :
    Summable (fun p : ℕ × ℕ => poissonMass rate p.1 * affineDiscreteMass β u d p.1 p.2) := by
  apply (summable_prod_of_nonneg
    (f := fun p : ℕ × ℕ => poissonMass rate p.1 * affineDiscreteMass β u d p.1 p.2)
    (fun p => mul_nonneg (poissonMass_nonneg hrate _) (affineDiscreteMass_nonneg hβ u d hu _ _))).mpr
  constructor
  · intro n
    exact (hasSum_affineDiscreteMass hβ u d n).summable.mul_left (poissonMass rate n)
  · simp only [tsum_mul_left]
    convert (hasSum_poissonMass rate).summable using 1
    funext n
    rw [(hasSum_affineDiscreteMass hβ u d n).tsum_eq, mul_one]

/-- The discrete side of the scalar forward gateway, expressed as a generating function. -/
theorem hasSum_poissonMass_affineDiscreteMass_mul_pow {β rate : ℝ} (hβ : 0 < β) (hrate : 0 ≤ rate)
    (u d : ℝ≥0) (hu : (u : ℝ) ≤ 1 + (d : ℝ))
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasSum (fun m => (∑' n, poissonMass rate n * affineDiscreteMass β u d n m) * z ^ m)
      ((1 + (d : ℝ) * (1 - z)) ^ (-β) *
        Real.exp (-rate * (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z)))) := by
  have hp := summable_poissonMass_affineDiscreteMass hβ hrate u d hu
  have hpz : Summable (Function.uncurry fun k b =>
      poissonMass rate k * affineDiscreteMass β u d k b * z ^ b) := by
    apply hp.of_nonneg_of_le
    · intro p
      exact mul_nonneg (mul_nonneg (poissonMass_nonneg hrate _) (affineDiscreteMass_nonneg hβ u d hu _ _))
        (pow_nonneg hz _)
    · intro p
      exact mul_le_of_le_one_right
        (mul_nonneg (poissonMass_nonneg hrate _) (affineDiscreteMass_nonneg hβ u d hu _ _))
        (pow_le_one₀ hz hz')
  have hs : Summable (fun m => (∑' n, poissonMass rate n * affineDiscreteMass β u d n m) * z ^ m) := by
    convert hpz.prod_symm.prod using 1
    funext m
    exact (tsum_mul_right).symm
  convert hs.hasSum using 1
  symm
  calc
    _ = ∑' m, ∑' n, poissonMass rate n * affineDiscreteMass β u d n m * z ^ m := by
      congr 1; funext m; exact (tsum_mul_right).symm
    _ = ∑' n, ∑' m, poissonMass rate n * affineDiscreteMass β u d n m * z ^ m := hpz.tsum_comm
    _ = (1 + (d : ℝ) * (1 - z)) ^ (-β) *
        (∑' n, poissonMass rate n *
          (1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z))) ^ n) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [show (fun m => poissonMass rate n * affineDiscreteMass β u d n m * z ^ m) =
          (fun m => poissonMass rate n * (affineDiscreteMass β u d n m * z ^ m)) by funext m; ring,
        tsum_mul_left, (hasSum_affineDiscreteMass_mul_pow hβ u d n hz hz').tsum_eq]
      ring
    _ = _ := by
      rw [(hasSum_poissonMass_mul_pow rate _).tsum_eq]
      congr 2
      ring

theorem hasSum_poissonMass_affineDiscreteMass {β rate : ℝ} (hβ : 0 < β) (hrate : 0 ≤ rate)
    (u d : ℝ≥0) (hu : (u : ℝ) ≤ 1 + (d : ℝ)) :
    HasSum (fun m => ∑' n, poissonMass rate n * affineDiscreteMass β u d n m) 1 := by
  simpa using hasSum_poissonMass_affineDiscreteMass_mul_pow hβ hrate u d hu (z := 1) (by norm_num) le_rfl

private theorem balance_powers {β σ u d : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d)
    (hbal : σ * (1 - u) = d) (k a b : ℕ) :
    σ ^ (k + a) * (u / (1 + d)) ^ k * (1 - u / (1 + d)) ^ a * d ^ b /
        ((1 + σ) ^ (β + ((k + a : ℕ) : ℝ)) * (1 + d) ^ (β + ((k + b : ℕ) : ℝ))) =
    σ ^ (k + b) * (u / (1 + d)) ^ k * (1 - u / (1 + d)) ^ b * d ^ a /
        ((1 + σ) ^ (β + ((k + b : ℕ) : ℝ)) * (1 + d) ^ (β + ((k + a : ℕ) : ℝ))) := by
  have hs1 : 0 < 1 + σ := by positivity
  have hd1 : 0 < 1 + d := by positivity
  have hq : 1 - u / (1 + d) = d * (1 + σ) / (σ * (1 + d)) := by
    field_simp
    nlinarith
  rw [hq]
  simp only [Nat.cast_add, Real.rpow_add hs1, Real.rpow_add hd1,
    Real.rpow_natCast, pow_add, mul_pow, div_pow]
  field_simp

private theorem balance_term {β σ u d : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hd : 0 ≤ d)
    (hbal : σ * (1 - u) = d) (k a b : ℕ) :
    negativeBinomialMass β σ (k + a) *
        (binomialMass (u / (1 + d)) (k + a) k * negativeBinomialMass (β + (k : ℝ)) d b) =
    negativeBinomialMass β σ (k + b) *
        (binomialMass (u / (1 + d)) (k + b) k * negativeBinomialMass (β + (k : ℝ)) d a) := by
  have hp := balance_powers (β := β) hσ hd hbal k a b
  let C : ℝ := Real.Gamma (β + (k + a : ℕ)) * Real.Gamma (β + (k + b : ℕ)) /
    (Real.Gamma β * Real.Gamma (β + (k : ℝ)) * (k.factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))
  convert congrArg (fun q : ℝ => C * q) hp using 1 <;>
    simp only [negativeBinomialMass, binomialMass, Nat.le_add_right, ite_true,
      Nat.cast_choose ℝ (Nat.le_add_right k a), Nat.cast_choose ℝ (Nat.le_add_right k b),
      Nat.add_sub_cancel_left, Nat.cast_add, C, add_assoc] <;>
    field_simp

theorem affineDiscreteMass_detailedBalance {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (u d : ℝ≥0) (hbal : σ * (1 - (u : ℝ)) = (d : ℝ)) (a b : ℕ) :
    negativeBinomialMass β σ a * affineDiscreteMass β u d a b =
      negativeBinomialMass β σ b * affineDiscreteMass β u d b a := by
  simp only [affineDiscreteMass, Finset.mul_sum]
  rw [Nat.min_comm b a]
  apply Finset.sum_congr rfl
  intro k hk
  have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
  have hkb : k ≤ b := by have := Finset.mem_range.mp hk; omega
  simpa only [Nat.add_sub_of_le hka, Nat.add_sub_of_le hkb] using
    balance_term hβ hσ d.coe_nonneg hbal k (a - k) (b - k)

/-- The stationary negative-binomial scalar law is invariant under the matching affine transition. -/
theorem hasSum_negativeBinomialMass_affineDiscreteMass {β σ : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (u d : ℝ≥0)
    (hbal : σ * (1 - (u : ℝ)) = (d : ℝ)) (b : ℕ) :
    HasSum (fun a => negativeBinomialMass β σ a * affineDiscreteMass β u d a b)
      (negativeBinomialMass β σ b) := by
  have h := (hasSum_affineDiscreteMass hβ u d b).mul_left (negativeBinomialMass β σ b)
  simp only [mul_one] at h
  exact h.congr_fun (fun a => affineDiscreteMass_detailedBalance hβ hσ u d hbal a b)

private theorem nb_descFactorial_shift {β d : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (r j : ℕ) :
    ((j + r).descFactorial r : ℝ) * negativeBinomialMass β d (j + r) =
      (ascPochhammer ℝ r).eval β * d ^ r * negativeBinomialMass (β + (r : ℝ)) d j := by
  have hfac : (j.factorial : ℝ) * ((j + r).descFactorial r : ℝ) = ((j + r).factorial : ℝ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left r j))
  rw [← gamma_ratio_eq_eval_ascPochhammer hβ]
  simp only [negativeBinomialMass, Nat.cast_add, pow_add]
  rw [show β + ((j : ℝ) + (r : ℝ)) = β + (r : ℝ) + (j : ℝ) by ring]
  have hg : Real.Gamma (β + (r : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hf : ((j + r).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j + r)
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp
  linear_combination (d ^ j * d ^ r) * hfac
theorem hasSum_negativeBinomialMass_mul_descFactorial {β d : ℝ}
    (hβ : 0 < β) (hd : 0 ≤ d) (r : ℕ) :
    HasSum (fun m => negativeBinomialMass β d m * (m.descFactorial r : ℝ))
      ((ascPochhammer ℝ r).eval β * d ^ r) := by
  have ht : HasSum (fun j => negativeBinomialMass β d (j + r) * ((j + r).descFactorial r : ℝ))
      ((ascPochhammer ℝ r).eval β * d ^ r) := by
    have h := (hasSum_negativeBinomialMass (show 0 < β + (r : ℝ) by positivity) hd).mul_left
      ((ascPochhammer ℝ r).eval β * d ^ r)
    convert h using 1
    · funext j
      rw [mul_comm (negativeBinomialMass β d (j + r))]
      exact nb_descFactorial_shift hβ hd r j
    · simp only [mul_one]
  have hs := HasSum.sum_range_add
    (f := fun m => negativeBinomialMass β d m * (m.descFactorial r : ℝ)) (k := r) ht
  have hz : (∑ m ∈ Finset.range r, negativeBinomialMass β d m * (m.descFactorial r : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, mul_zero]
  simpa only [hz, zero_add] using hs

private theorem binomialMass_descFactorial_shift (p : ℝ) (r a j : ℕ) (hj : j ≤ a) :
    binomialMass p (r + a) (j + r) * ((j + r).descFactorial r : ℝ) =
      ((r + a).descFactorial r : ℝ) * p ^ r * binomialMass p a j := by
  have hja : j + r ≤ r + a := by omega
  have hc : (r + a).choose (j + r) * (j + r).descFactorial r =
      (r + a).descFactorial r * a.choose j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = r.factorial * ((r + a).choose (j + r) * (j + r).choose r) := by ring
      _ = _ := by rw [Nat.choose_mul (by omega)]; simp; ring
  simp only [binomialMass, ite_eq_left hja, ite_eq_left hj,
    show r + a - (j + r) = a - j by omega, pow_add]
  have hc' : ((r + a).choose (j + r) : ℝ) * ((j + r).descFactorial r : ℝ) =
      ((r + a).descFactorial r : ℝ) * (a.choose j : ℝ) := by exact_mod_cast hc
  linear_combination (p ^ j * p ^ r * (1 - p) ^ (a - j)) * hc'

theorem sum_binomialMass_mul_descFactorial (p : ℝ) (a r : ℕ) :
    (∑ m ∈ Finset.range (a + 1), binomialMass p a m * (m.descFactorial r : ℝ)) =
      (a.descFactorial r : ℝ) * p ^ r := by
  by_cases hra : r ≤ a
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hra
    rw [show r + a + 1 = r + (a + 1) by omega, Finset.sum_range_add]
    have hz : (∑ m ∈ Finset.range r,
        binomialMass p (r + a) m * (m.descFactorial r : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, mul_zero]
    rw [hz, zero_add]
    calc
      _ = ∑ j ∈ Finset.range (a + 1),
          ((r + a).descFactorial r : ℝ) * p ^ r * binomialMass p a j := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa only [Nat.add_comm r j] using binomialMass_descFactorial_shift p r a j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by rw [← Finset.mul_sum, sum_binomialMass, mul_one]
  · rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Nat.descFactorial_of_lt (by have := Finset.mem_range.mp hm; omega), Nat.cast_zero, mul_zero]
theorem negativeBinomialMass_pos {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) (m : ℕ) :
    0 < negativeBinomialMass β d m := by
  unfold negativeBinomialMass
  have := Real.Gamma_pos_of_pos hβ
  have := Real.Gamma_pos_of_pos (show 0 < β + (m : ℝ) by positivity)
  positivity

theorem affineDiscreteMass_pos {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : (u : ℝ) < 1 + (d : ℝ)) (hd : 0 < (d : ℝ)) (a b : ℕ) :
    0 < affineDiscreteMass β u d a b := by
  apply Finset.sum_pos'
  · intro k hk
    exact mul_nonneg (binomialMass_nonneg (by positivity)
      ((div_le_one (by positivity)).mpr hu.le) a k)
      (negativeBinomialMass_nonneg (by positivity) d.coe_nonneg _)
  · refine ⟨0, by simp, ?_⟩
    have hp : 0 < 1 - (u : ℝ) / (1 + (d : ℝ)) := by
      apply sub_pos.mpr
      exact (div_lt_one (by positivity)).mpr hu
    simp only [binomialMass, zero_le, ite_true, Nat.choose_zero_right,
      Nat.cast_one, Nat.cast_zero, pow_zero, Nat.sub_zero, one_mul, add_zero]
    exact mul_pos (pow_pos hp a) (negativeBinomialMass_pos hβ hd b)

theorem descFactorial_add (k m r : ℕ) :
    ((k + m).descFactorial r : ℝ) =
      ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * (k.descFactorial l : ℝ) * (m.descFactorial (r - l) : ℝ) := by
  have h := Ring.descPochhammer_smeval_add (r := (k : ℝ)) (s := (m : ℝ)) r (Commute.all _ _)
  rw [← Nat.cast_add, Polynomial.descPochhammer_smeval_eq_descFactorial] at h
  simp only [Polynomial.descPochhammer_smeval_eq_descFactorial] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun l j => (r.choose l : ℝ) * ((k.descFactorial l : ℝ) * (m.descFactorial j : ℝ))) r] at h
  simpa only [mul_assoc] using h

theorem hasSum_shifted_negativeBinomialMass_mul_descFactorial {β d : ℝ}
    (hβ : 0 < β) (hd : 0 ≤ d) (k r : ℕ) :
    HasSum (fun m => negativeBinomialMass (β + (k : ℝ)) d m * ((k + m).descFactorial r : ℝ))
      (∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * (k.descFactorial l : ℝ) *
        (ascPochhammer ℝ (r - l)).eval (β + (k : ℝ)) * d ^ (r - l)) := by
  have h := hasSum_sum (s := Finset.range (r + 1)) (fun l hl =>
    (hasSum_negativeBinomialMass_mul_descFactorial (show 0 < β + (k : ℝ) by positivity) hd (r - l)).mul_left
      ((r.choose l : ℝ) * (k.descFactorial l : ℝ)))
  simp only [← mul_assoc] at h
  convert h using 1
  funext m
  rw [descFactorial_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring
private theorem hasSum_padded_shifted_negativeBinomialMass_mul_descFactorial {β d : ℝ}
    (hβ : 0 < β) (hd : 0 ≤ d) (k r : ℕ) :
    HasSum (fun b => if k ≤ b then
        negativeBinomialMass (β + (k : ℝ)) d (b - k) * (b.descFactorial r : ℝ) else 0)
      (∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * (k.descFactorial l : ℝ) *
        (ascPochhammer ℝ (r - l)).eval (β + (k : ℝ)) * d ^ (r - l)) := by
  have ht : HasSum (fun m => if k ≤ m + k then
      negativeBinomialMass (β + (k : ℝ)) d (m + k - k) * ((m + k).descFactorial r : ℝ) else 0)
      (∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * (k.descFactorial l : ℝ) *
        (ascPochhammer ℝ (r - l)).eval (β + (k : ℝ)) * d ^ (r - l)) := by
    simpa only [Nat.le_add_left, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, Nat.add_sub_cancel_right, Nat.add_comm] using
      hasSum_shifted_negativeBinomialMass_mul_descFactorial hβ hd k r
  have hs := HasSum.sum_range_add (k := k)
    (f := fun b => if k ≤ b then
      negativeBinomialMass (β + (k : ℝ)) d (b - k) * (b.descFactorial r : ℝ) else 0) ht
  have hz : (∑ b ∈ Finset.range k, if k ≤ b then
      negativeBinomialMass (β + (k : ℝ)) d (b - k) * (b.descFactorial r : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right (by have := Finset.mem_range.mp hb; omega)
  simpa only [hz, zero_add] using hs

theorem hasSum_affineDiscreteMass_mul_descFactorial {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (a r : ℕ) :
    HasSum (fun b => affineDiscreteMass β u d a b * (b.descFactorial r : ℝ))
      (∑ k ∈ Finset.range (a + 1), binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k *
        (∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * (k.descFactorial l : ℝ) *
          (ascPochhammer ℝ (r - l)).eval (β + (k : ℝ)) * (d : ℝ) ^ (r - l))) := by
  have h := hasSum_sum (s := Finset.range (a + 1)) (fun k hk =>
    (hasSum_padded_shifted_negativeBinomialMass_mul_descFactorial hβ d.coe_nonneg k r).mul_left
      (binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k))
  convert h using 1
  funext b
  rw [affineDiscreteMass_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp_all [mul_assoc]


theorem hasSum_affineDiscreteMass_gamma_laplace {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    (u d : ℝ≥0) (a : ℕ) :
    HasSum (fun m => affineDiscreteMass β u d a m *
      (∫ x in Ioi (0 : ℝ), gammaDensity (β + (m : ℝ)) x * Real.exp (-(s * x))))
      ((1 + (1 + (d : ℝ)) * s) ^ (-β) *
        (1 - (u : ℝ) * s / (1 + (1 + (d : ℝ)) * s)) ^ a) := by
  have hs1 : 0 < 1 + s := by positivity
  have hz0 : 0 ≤ (1 + s)⁻¹ := by positivity
  have hz1 : (1 + s)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith
  have hA : 0 < 1 + (d : ℝ) * (1 - (1 + s)⁻¹) := by positivity
  have hden : (1 + s) * (1 + (d : ℝ) * (1 - (1 + s)⁻¹)) =
      1 + (1 + (d : ℝ)) * s := by
    field_simp
    ring
  have hw : 1 - (1 + s)⁻¹ = s / (1 + s) := by
    field_simp
    ring
  have hfrac : (u : ℝ) * (1 - (1 + s)⁻¹) / (1 + (d : ℝ) * (1 - (1 + s)⁻¹)) =
      (u : ℝ) * s / (1 + (1 + (d : ℝ)) * s) := by
    conv_rhs => rw [← hden, div_mul_eq_div_div]
    rw [hw]
    ring
  have h := (hasSum_affineDiscreteMass_mul_pow hβ u d a hz0 hz1).mul_left ((1 + s)⁻¹ ^ β)
  convert h using 1
  · funext m
    rw [integral_gammaDensity_laplace (show 0 < β + (m : ℝ) by positivity) hs1, one_div,
      Real.rpow_add (inv_pos.mpr hs1), Real.rpow_natCast]
    ring
  · rw [hfrac, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le, ← mul_assoc,
      ← Real.mul_rpow hs1.le hA.le, hden]

theorem hasSum_criticalDiscrete_gamma_laplace {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    (d : ℝ≥0) (a : ℕ) :
    HasSum (fun m => affineDiscreteMass β 1 d a m *
      (∫ x in Ioi (0 : ℝ), gammaDensity (β + (m : ℝ)) x * Real.exp (-(s * x))))
      ((1 + (1 + (d : ℝ)) * s) ^ (-β) *
        ((1 + (d : ℝ) * s) / (1 + (1 + (d : ℝ)) * s)) ^ a) := by
  have h := hasSum_affineDiscreteMass_gamma_laplace hβ hs 1 d a
  simp only [NNReal.coe_one, one_mul] at h
  convert h using 1
  congr 2
  field_simp
  ring

theorem affineDiscreteMass_mul_pow_le {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : (u : ℝ) ≤ 1 + (d : ℝ)) (a b : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    affineDiscreteMass β u d a b * z ^ b ≤
      (1 + (d : ℝ) * (1 - z)) ^ (-β) *
        (1 - (u : ℝ) * (1 - z) / (1 + (d : ℝ) * (1 - z))) ^ a := by
  have h := hasSum_affineDiscreteMass_mul_pow hβ u d a hz hz'
  rw [← h.tsum_eq]
  exact h.summable.le_tsum b (fun n hn => mul_nonneg (affineDiscreteMass_nonneg hβ u d hu _ _) (pow_nonneg hz _))

theorem continuous_affineDiscreteMass {β : ℝ} (hβ : 0 ≤ β) (a b : ℕ) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 => affineDiscreteMass β p.1 p.2 a b) := by
  unfold affineDiscreteMass
  apply continuous_finsetSum
  intro k hk
  have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
  simp only [binomialMass, ite_eq_left hka, negativeBinomialMass]
  fun_prop (disch := intros; positivity)

end LeanGateway
