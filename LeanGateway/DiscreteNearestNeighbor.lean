module

public import LeanGateway.DiscreteChamberGenerator
public import Mathlib.Order.Preorder.Finite

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators NNReal
namespace LeanGateway
noncomputable section

/-- A permutation of ordered natural sites which changes only one matched site
by at most one cannot cross another site. -/
theorem perm_eq_one_of_one_step {n : ℕ} (x y : DChamber n)
    (π : Equiv.Perm (Fin n)) (k : Fin n)
    (hmatch : ∀ j, j ≠ k → y.val j = x.val (π j))
    (hstep : x.val (π k) ≤ y.val k + 1 ∧ y.val k ≤ x.val (π k) + 1) : π = 1 := by
  have hstrict : StrictMono (fun i => x.val (π i)) := by
    intro i j hij
    change x.val (π i) < x.val (π j)
    have hne : x.val (π i) ≠ x.val (π j) := fun h => hij.ne (π.injective (x.property.injective h))
    have hle : x.val (π i) ≤ x.val (π j) := by
      by_cases hi : i = k
      · subst i
        have hj : j ≠ k := by omega
        have hm := hmatch j hj
        have hy := y.property hij
        omega
      · by_cases hj : j = k
        · subst j
          have hm := hmatch i hi
          have hy := y.property hij
          omega
        · rw [← hmatch i hi, ← hmatch j hj]
          exact (y.property hij).le
    omega
  have hmono : StrictMono π := fun i j hij => x.property.lt_iff_lt.mp (hstrict hij)
  exact Equiv.ext (fun i => congrFun hmono.eq_id i)

/-- The ordered determinant generator retains only the identity permutation. -/
theorem determinantEntryDerivative_eq_oneCoordinate {n : ℕ} (q : ℕ → ℕ → ℝ)
    (hq : ∀ a b, q a b ≠ 0 → a ≤ b + 1 ∧ b ≤ a + 1) (x y : DChamber n) :
    determinantEntryDerivative q x y =
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) *
        q (x.val i) (y.val i) := by
  unfold determinantEntryDerivative
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro π hπ hπne
    have hzero (k : Fin n) :
        (∏ j ∈ Finset.univ.erase k, if y.val j = x.val (π j) then (1 : ℝ) else 0) *
          q (x.val (π k)) (y.val k) = 0 := by
      by_contra hn
      have hp := (mul_ne_zero_iff.mp hn).1
      have hqne := (mul_ne_zero_iff.mp hn).2
      have hmatch (j : Fin n) (hj : j ≠ k) : y.val j = x.val (π j) := by
        have hterm := (Finset.prod_ne_zero_iff.mp hp) j (by simp [hj])
        split_ifs at hterm with heq
        · exact heq
        · exact False.elim (hterm rfl)
      exact hπne (perm_eq_one_of_one_step x y π k hmatch (hq _ _ hqne))
    simp only [Finset.sum_eq_zero (fun k _ => hzero k), mul_zero]
  · simp

/-- An equivalent form with the unchanged coordinates expressed as one condition. -/
theorem determinantEntryDerivative_eq_singleSite {n : ℕ} (q : ℕ → ℕ → ℝ)
    (hq : ∀ a b, q a b ≠ 0 → a ≤ b + 1 ∧ b ≤ a + 1) (x y : DChamber n) :
    determinantEntryDerivative q x y =
      ∑ i : Fin n, if ∀ j : Fin n, j ≠ i → y.val j = x.val j then q (x.val i) (y.val i) else 0 := by
  classical
  rw [determinantEntryDerivative_eq_oneCoordinate q hq x y]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hall : ∀ j : Fin n, j ≠ i → y.val j = x.val j
  · rw [ite_eq_left hall]
    have hp : (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      exact ite_eq_left (hall j (Finset.mem_erase.mp hj).1)
    rw [hp, one_mul]
  · rw [ite_eq_right hall]
    have hnot : ∃ j : Fin n, j ≠ i ∧ y.val j ≠ x.val j := by simpa only [not_forall, not_imp, exists_prop] using hall
    obtain ⟨j, hji, hj⟩ := hnot
    have hp : (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (by simp [hji]) (ite_eq_right hj)
    rw [hp, zero_mul]

theorem criticalScalarEntryRate_support (β : ℝ) (a b : ℕ)
    (h : criticalScalarEntryRate β a b ≠ 0) : a ≤ b + 1 ∧ b ≤ a + 1 := by
  unfold criticalScalarEntryRate at h
  split_ifs at h <;> simp_all <;> omega

theorem stationaryScalarEntryRate_support (β σ : ℝ) (a b : ℕ)
    (h : stationaryScalarEntryRate β σ a b ≠ 0) : a ≤ b + 1 ∧ b ≤ a + 1 := by
  unfold stationaryScalarEntryRate at h
  split_ifs at h <;> simp_all <;> omega

/-- The critical ordered generator is the Vandermonde-weighted sum of allowed
one-coordinate birth–death rates. -/
theorem hasDerivWithinAt_criticalNearestNeighborDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : DChamber n) :
    HasDerivWithinAt (fun t : ℝ => discreteAffineDensity β 1 t.toNNReal x y)
      (vandermonde (dReal y) / vandermonde (dReal x) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) *
          criticalScalarEntryRate β (x.val i) (y.val i)) (Ici 0) 0 := by
  have h := hasDerivWithinAt_criticalDiscreteAffineDensity hβ x y
  rw [determinantEntryDerivative_eq_oneCoordinate _ (criticalScalarEntryRate_support β) x y] at h
  exact h

private theorem identityMatching_det {n : ℕ} (x y : DChamber n) :
    (Matrix.of fun i j : Fin n => if y.val j = x.val i then (1 : ℝ) else 0).det =
      if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    have hm : (Matrix.of fun i j : Fin n => if x.val j = x.val i then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply, x.property.injective.eq_iff, eq_comm]
    simp [hm]
  · rw [ite_eq_right hxy, Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro π hπ
    have hp : (∏ i : Fin n, if y.val i = x.val (π i) then (1 : ℝ) else 0) = 0 := by
      by_contra hn
      have hmatch (i : Fin n) : y.val i = x.val (π i) := by
        have ht := (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
        split_ifs at ht with heq
        · exact heq
        · exact False.elim (ht rfl)
      have hmono : StrictMono π := by
        intro i j hij
        apply x.property.lt_iff_lt.mp
        rw [← hmatch i, ← hmatch j]
        exact y.property hij
      have hπid := hmono.eq_id
      apply hxy
      apply Subtype.ext
      funext i
      simpa only [congrFun hπid i, id_eq] using (hmatch i).symm
    simp only [Matrix.of_apply, hp, mul_zero]

/-- The stationary ordered generator has the same one-coordinate form with
the diagonal Vandermonde attenuation contribution. -/
theorem hasDerivWithinAt_stationaryNearestNeighborDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (σ : ℝ≥0) (x y : DChamber n) :
    HasDerivWithinAt (fun t : ℝ => discreteAffineDensity β (decay t.toNNReal)
      (σ * (1 - decay t.toNNReal)) x y)
      (vandermonde (dReal y) / vandermonde (dReal x) *
        ((if x = y then (degree n : ℝ) else 0) +
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if y.val j = x.val j then (1 : ℝ) else 0) *
            stationaryScalarEntryRate β σ (x.val i) (y.val i))) (Ici 0) 0 := by
  have h := hasDerivWithinAt_stationaryDiscreteAffineDensity hβ σ x y
  rw [determinantEntryDerivative_eq_oneCoordinate _ (stationaryScalarEntryRate_support β σ) x y,
    identityMatching_det] at h
  simpa only [mul_ite, mul_one, mul_zero] using h


end
end LeanGateway
