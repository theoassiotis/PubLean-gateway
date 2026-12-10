module

public import LeanGateway.ScalarLaws

@[expose] public section

open Set

namespace LeanGateway

theorem summable_mul_pow_of_summable {a : ℕ → ℝ} (ha : Summable a) {z : ℝ}
    (hz : ‖z‖ ≤ 1) : Summable (fun k => a k * z ^ k) := by
  refine ha.norm.of_norm_bounded fun k => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private theorem head_zero_of_pgf_zero {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, (∑' k, a k * z ^ k) = 0) :
    a 0 = 0 := by
  by_contra hzero
  let b (k : ℕ) := a (k + 1)
  have hb : Summable b := (summable_nat_add_iff 1).mpr ha
  let B := ∑' k, ‖b k‖
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hBp : 0 < B + 1 := by positivity
  let z := min (1 / 2 : ℝ) (‖a 0‖ / (2 * (B + 1)))
  have hz : 0 < z := lt_min (by norm_num) (div_pos (norm_pos_iff.mpr hzero) (by positivity))
  have hz₁ : z < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos hz] using hz₁.le
  have hLe (k : ℕ) : ‖b k * z ^ k‖ ≤ ‖b k‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_norm)
  have hsNorm : Summable (fun k => ‖b k * z ^ k‖) := hb.norm.of_norm_bounded (by
    simpa only [norm_norm] using hLe)
  have hTail : ‖∑' k, b k * z ^ k‖ ≤ B :=
    (norm_tsum_le_tsum_norm hsNorm).trans (hsNorm.tsum_le_tsum hLe hb.norm)
  have hsplit := (summable_mul_pow_of_summable ha hz_norm).tsum_eq_zero_add
  have htailMul : (∑' k : ℕ, a (k + 1) * z ^ (k + 1)) = z * ∑' k, b k * z ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by simp only [b, pow_succ]; ring
  rw [pow_zero, mul_one, htailMul, h z ⟨hz, hz₁⟩] at hsplit
  have hhead : a 0 = -(z * ∑' k, b k * z ^ k) := by linarith only [hsplit]
  have hheadLe : ‖a 0‖ ≤ z * B := by
    rw [hhead, norm_neg, norm_mul, Real.norm_eq_abs z, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left hTail hz.le
  have hsmall : z * (B + 1) ≤ ‖a 0‖ / 2 := by
    calc
      _ ≤ (‖a 0‖ / (2 * (B + 1))) * (B + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hBp.le
      _ = _ := by field_simp [hBp.ne']
  linarith [norm_pos_iff.mpr hzero, show z * (B + 1) = z * B + z by ring]

private theorem eq_zero_of_pgf_zero {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, (∑' k, a k * z ^ k) = 0) : a = 0 := by
  funext n
  change a n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hTail := (summable_nat_add_iff n).mpr ha
    have heq : (fun k => a (k + n)) 0 = 0 :=
      head_zero_of_pgf_zero hTail (fun z hz => by
        have hz_norm : ‖z‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos hz.1] using hz.2.le
        have hsplit := (summable_mul_pow_of_summable ha hz_norm).sum_add_tsum_nat_add n
        have hpre : (∑ k ∈ Finset.range n, a k * z ^ k) = 0 := by
          exact Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.mp hk), zero_mul]
        have hmul : (∑' k : ℕ, a (k + n) * z ^ (k + n)) =
            z ^ n * ∑' k, a (k + n) * z ^ k := by
          rw [← tsum_mul_left]
          exact tsum_congr fun k => by rw [pow_add]; ring
        rw [hpre, zero_add, hmul, h z hz] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left (pow_pos hz.1 n).ne')
    simpa using heq

/-- A probability-generating function on the positive unit interval determines
all coefficients of an absolutely summable real sequence. -/
theorem eq_of_tsum_mul_pow_eq {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, (∑' n, a n * z ^ n) = ∑' n, b n * z ^ n) : a = b := by
  have hz : (fun k => a k - b k) = 0 := eq_zero_of_pgf_zero (ha.sub hb) (fun z hz => by
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos hz.1] using hz.2.le
    simp only [sub_mul]
    rw [(summable_mul_pow_of_summable ha hz_norm).tsum_sub
      (summable_mul_pow_of_summable hb hz_norm), h z hz, sub_self])
  exact funext fun k => sub_eq_zero.mp (congrFun hz k)

end LeanGateway
