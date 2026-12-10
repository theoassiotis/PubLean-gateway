module

public import LeanGateway.Statements

@[expose] public section

namespace LeanGateway

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators NNReal

/-- A strictly positive stochastic matrix has at most one invariant probability vector.
The proof evolves the pointwise overlap `min p q`, whose total mass is preserved. -/
theorem invariant_probability_vector_unique {α : Type*} (P : α → α → ℝ≥0∞)
    (hP : ∀ i j, 0 < P i j) (hrow : ∀ i, ∑' j, P i j = 1)
    (p q : α → ℝ≥0∞) (hp : ∑' i, p i = 1) (hq : ∑' i, q i = 1)
    (hpstat : ∀ j, ∑' i, p i * P i j = p j)
    (hqstat : ∀ j, ∑' i, q i * P i j = q j) : p = q := by
  classical
  let r : α → ℝ≥0∞ := fun i => min (p i) (q i)
  let R : α → ℝ≥0∞ := fun j => ∑' i, r i * P i j
  have hle (j : α) : R j ≤ r j := by
    apply le_min
    · calc
        R j ≤ ∑' i, p i * P i j := ENNReal.tsum_le_tsum fun i =>
          mul_le_mul' (min_le_left (p i) (q i)) le_rfl
        _ = p j := hpstat j
    · calc
        R j ≤ ∑' i, q i * P i j := ENNReal.tsum_le_tsum fun i =>
          mul_le_mul' (min_le_right (p i) (q i)) le_rfl
        _ = q j := hqstat j
  have hsum : ∑' j, R j = ∑' i, r i := by
    dsimp only [R]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hrow, mul_one]
  have hrfin : (∑' i, r i) ≠ ⊤ := by
    have hb : (∑' i, r i) ≤ 1 := by
      calc
        (∑' i, r i) ≤ ∑' i, p i := ENNReal.tsum_le_tsum fun i => min_le_left _ _
        _ = 1 := hp
    exact (lt_of_le_of_lt hb (by simp : (1 : ℝ≥0∞) < ⊤)).ne
  have hRfin : (∑' i, R i) ≠ ⊤ := by rwa [hsum]
  have heq (j : α) : R j = r j := by
    apply le_antisymm (hle j)
    by_contra hnot
    have hstrict := ENNReal.tsum_lt_tsum hRfin hle (lt_of_not_ge hnot)
    rw [hsum] at hstrict
    exact (lt_irrefl _ hstrict)
  have hPfin (i j : α) : P i j ≠ ⊤ := by
    have hb : P i j ≤ 1 := (ENNReal.le_tsum j).trans_eq (hrow i)
    exact (lt_of_le_of_lt hb (by simp : (1 : ℝ≥0∞) < ⊤)).ne
  have hmix : ¬∃ a b, q a < p a ∧ p b < q b := by
    rintro ⟨a, b, ha, hb⟩
    have hterm : r a * P a b < p a * P a b := by
      dsimp only [r]
      rw [min_eq_right ha.le]
      exact ENNReal.mul_lt_mul_left (hP a b).ne' (hPfin a b) ha
    have hRbfin : (∑' i, r i * P i b) ≠ ⊤ := by
      change R b ≠ ⊤
      have hb' : R b ≤ 1 := by
        calc
          R b ≤ p b := (hle b).trans (min_le_left _ _)
          _ ≤ ∑' i, p i := ENNReal.le_tsum b
          _ = 1 := hp
      exact (lt_of_le_of_lt hb' (by simp : (1 : ℝ≥0∞) < ⊤)).ne
    have hstrict := ENNReal.tsum_lt_tsum hRbfin
      (fun i => mul_le_mul' (min_le_left (p i) (q i)) le_rfl) hterm
    rw [hpstat b] at hstrict
    change R b < p b at hstrict
    rw [heq b, show r b = p b from min_eq_left hb.le] at hstrict
    exact (lt_irrefl _ hstrict)
  funext i
  rcases lt_trichotomy (p i) (q i) with hi | hi | hi
  · have hpoint (a : α) : p a ≤ q a := by
      by_contra ha
      exact hmix ⟨a, i, lt_of_not_ge ha, hi⟩
    have hstrict := ENNReal.tsum_lt_tsum (show (∑' a, p a) ≠ ⊤ by rw [hp]; simp) hpoint hi
    rw [hp, hq] at hstrict
    exact False.elim (lt_irrefl _ hstrict)
  · exact hi
  · have hpoint (b : α) : q b ≤ p b := by
      by_contra hb
      exact hmix ⟨i, b, hi, lt_of_not_ge hb⟩
    have hstrict := ENNReal.tsum_lt_tsum (show (∑' a, q a) ≠ ⊤ by rw [hq]; simp) hpoint hi
    rw [hq, hp] at hstrict
    exact False.elim (lt_irrefl _ hstrict)

/-- A countable Markov kernel with positive singleton transition probabilities
has at most one invariant probability measure. -/
theorem invariant_probability_unique_of_strictly_positive {α : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (P : Kernel α α) [IsMarkovKernel P] (hP : ∀ a b, 0 < P a {b})
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : P ∘ₘ μ = μ) (hν : P ∘ₘ ν = ν) : μ = ν := by
  have hrow (a : α) : (∑' b, P a {b}) = 1 := by
    have h := lintegral_countable' (μ := P a) (fun _ : α => (1 : ℝ≥0∞))
    simpa using h.symm
  have hp : (∑' a, μ {a}) = 1 := by
    have h := lintegral_countable' (μ := μ) (fun _ : α => (1 : ℝ≥0∞))
    simpa using h.symm
  have hq : (∑' a, ν {a}) = 1 := by
    have h := lintegral_countable' (μ := ν) (fun _ : α => (1 : ℝ≥0∞))
    simpa using h.symm
  have hpstat (b : α) : (∑' a, μ {a} * P a {b}) = μ {b} := by
    have h := congrArg (fun ρ : Measure α => ρ {b}) hμ
    rw [Measure.bind_apply (measurableSet_singleton b) P.aemeasurable, lintegral_countable'] at h
    simpa only [mul_comm] using h
  have hqstat (b : α) : (∑' a, ν {a} * P a {b}) = ν {b} := by
    have h := congrArg (fun ρ : Measure α => ρ {b}) hν
    rw [Measure.bind_apply (measurableSet_singleton b) P.aemeasurable, lintegral_countable'] at h
    simpa only [mul_comm] using h
  have heq := invariant_probability_vector_unique (fun a b => P a {b}) hP hrow
    (fun a => μ {a}) (fun a => ν {a}) hp hq hpstat hqstat
  exact Measure.ext_of_singleton fun a => congrFun heq a

/-- Strict positivity at a single time suffices for uniqueness of an invariant
probability measure of a countable-state semigroup. -/
theorem invariant_probability_unique_of_strictly_positive_time {α : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (P : ℝ≥0 → Kernel α α) (t : ℝ≥0) [IsMarkovKernel (P t)]
    (hP : ∀ a b, 0 < P t a {b})
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsInvariant P μ) (hν : IsInvariant P ν) : μ = ν :=
  invariant_probability_unique_of_strictly_positive (P t) hP μ ν (hμ t) (hν t)

end LeanGateway
