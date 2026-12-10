module

public import LeanGateway.DiscreteGenerator

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators NNReal
namespace LeanGateway

noncomputable section

theorem hasDerivAt_negativeBinomialMass_zero {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    HasDerivAt (fun d : ℝ => negativeBinomialMass β d m)
      (if m = 0 then -β else if m = 1 then β else 0) 0 := by
  let C := Real.Gamma (β + (m : ℝ)) / (Real.Gamma β * (m.factorial : ℝ))
  have hn := ((hasDerivAt_id (0 : ℝ)).pow m).const_mul C
  have hd : HasDerivAt (fun d : ℝ => (1 + d) ^ (β + (m : ℝ))) (β + (m : ℝ)) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).rpow_const
      (p := β + (m : ℝ)) (Or.inl (by norm_num))) using 1 <;> simp
  have h := hn.div hd (by simp)
  convert h using 1
  · funext d
    rfl
  · dsimp [C]
    cases m with
    | zero => simp [(Real.Gamma_pos_of_pos hβ).ne']
    | succ m =>
      cases m with
      | zero => simp [Real.Gamma_add_one hβ.ne', (Real.Gamma_pos_of_pos hβ).ne']
      | succ m => simp
theorem hasDerivAt_binomialMass_one (a k : ℕ) :
    HasDerivAt (fun p : ℝ => binomialMass p a k)
      (if k = a then (a : ℝ) else if k + 1 = a then -(a : ℝ) else 0) 1 := by
  by_cases hka : k ≤ a
  · have h := (((hasDerivAt_id (1 : ℝ)).pow k).mul
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).pow (a - k))).const_mul
        (a.choose k : ℝ)
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at h
    convert h using 1
    · funext p
      simp only [binomialMass, ite_eq_left hka]
      ring
    · simp only [sub_self, one_pow, mul_one, zero_sub]
      by_cases heq : k = a
      · subst k
        simp
      · by_cases hnear : k + 1 = a
        · subst a
          simp [Nat.choose_succ_self_right]
        · have h0 : a - k ≠ 0 := by omega
          have h1 : a - k - 1 ≠ 0 := by omega
          simp [heq, hnear, h0, h1]
  · have heq : k ≠ a := by omega
    have hnear : k + 1 ≠ a := by omega
    simpa only [binomialMass, ite_eq_right hka, ite_eq_right heq, ite_eq_right hnear] using
      hasDerivAt_const (1 : ℝ) (0 : ℝ)

/-- Real parameter extension of the finite scalar transition formula. -/
def affineDiscreteMassReal (β u d : ℝ) (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (min a b + 1), binomialMass (u / (1 + d)) a k *
    negativeBinomialMass (β + (k : ℝ)) d (b - k)

private def entryDerivativeSum (β r q : ℝ) (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (min a b + 1),
    (r * (if k = a then (a : ℝ) else if k + 1 = a then -(a : ℝ) else 0) *
        (if b - k = 0 then 1 else 0) +
      (if k = a then 1 else 0) * q *
        (if b - k = 0 then -(β + (k : ℝ)) else if b - k = 1 then β + (k : ℝ) else 0))

/-- Exact entry rates for the affine parameter derivatives `r=p'(0)`, `q=d'(0)`. -/
def affineDiscreteEntryRate (β r q : ℝ) (a b : ℕ) : ℝ :=
  if b = a then (a : ℝ) * r - (β + (a : ℝ)) * q
  else if b = a + 1 then (β + (a : ℝ)) * q
  else if b + 1 = a then -(a : ℝ) * r else 0

private theorem entryDerivativeSum_eq (β r q : ℝ) (a b : ℕ) :
    entryDerivativeSum β r q a b = affineDiscreteEntryRate β r q a b := by
  unfold entryDerivativeSum affineDiscreteEntryRate
  by_cases hdiag : b = a
  · subst b
    simp only [ite_true, min_self]
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro k hk hka
      have hsub : a - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
      simp [hka, hsub]
    · simp
  · by_cases hup : b = a + 1
    · subst b
      have hmin : min a (a + 1) = a := by omega
      simp only [ite_eq_right hdiag, ite_true, hmin]
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro k hk hka
        have hsub : a + 1 - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
        simp [hka, hsub]
      · simp
    · by_cases hdown : b + 1 = a
      · subst a
        have hmin : min (b + 1) b = b := by omega
        simp only [ite_eq_right hdiag, ite_eq_right hup, ite_true, hmin]
        rw [Finset.sum_eq_single b]
        · simp; ring
        · intro k hk hkb
          have hka : k ≠ b + 1 := by have := Finset.mem_range.mp hk; omega
          have hsub : b - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
          simp [hka, hsub]
        · simp
      · simp only [ite_eq_right hdiag, ite_eq_right hup, ite_eq_right hdown]
        apply Finset.sum_eq_zero
        intro k hk
        have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
        have hkb : k ≤ b := by have := Finset.mem_range.mp hk; omega
        by_cases heqb : k = b
        · subst k
          simp [hdiag, hdown]
        · have hsub : b - k ≠ 0 := by omega
          by_cases heqa : k = a
          · subst k
            have hsub1 : b - a ≠ 1 := by omega
            simp [hsub, hsub1]
          · simp [heqa, hsub]

private theorem hasDerivAt_affineDiscreteMassReal_raw {β : ℝ} (hβ : 0 < β)
    {u d : ℝ → ℝ} {u' d' : ℝ} (hu : HasDerivAt u u' 0) (hd : HasDerivAt d d' 0)
    (hu0 : u 0 = 1) (hd0 : d 0 = 0) (a b : ℕ) :
    HasDerivAt (fun t => affineDiscreteMassReal β (u t) (d t) a b)
      (entryDerivativeSum β (u' - d') d' a b) 0 := by
  have hp : HasDerivAt (fun t => u t / (1 + d t)) (u' - d') 0 := by
    have hden := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hd
    have h := hu.div hden (by simp [hd0])
    convert h using 1
    simp [hu0, hd0]
  have hp0 : u 0 / (1 + d 0) = 1 := by simp [hu0, hd0]
  unfold affineDiscreteMassReal entryDerivativeSum
  apply HasDerivAt.fun_sum
  intro k hk
  have hshape : 0 < β + (k : ℝ) := by positivity
  have hbAt : HasDerivAt (fun p : ℝ => binomialMass p a k)
      (if k = a then (a : ℝ) else if k + 1 = a then -(a : ℝ) else 0) (u 0 / (1 + d 0)) := by
    simpa only [hp0] using hasDerivAt_binomialMass_one a k
  have hnAt : HasDerivAt (fun x : ℝ => negativeBinomialMass (β + (k : ℝ)) x (b - k))
      (if b - k = 0 then -(β + (k : ℝ)) else if b - k = 1 then β + (k : ℝ) else 0) (d 0) := by
    simpa only [hd0] using hasDerivAt_negativeBinomialMass_zero hshape (b - k)
  have h := (hbAt.comp 0 hp).mul (hnAt.comp 0 hd)
  simp only [Function.comp_apply, hu0, hd0, add_zero, div_one, binomialMass_one,
    negativeBinomialMass_zero_scale hshape] at h
  convert h using 1
  · funext t; rfl
  · ring

theorem hasDerivAt_affineDiscreteMassReal {β : ℝ} (hβ : 0 < β)
    {u d : ℝ → ℝ} {u' d' : ℝ} (hu : HasDerivAt u u' 0) (hd : HasDerivAt d d' 0)
    (hu0 : u 0 = 1) (hd0 : d 0 = 0) (a b : ℕ) :
    HasDerivAt (fun t => affineDiscreteMassReal β (u t) (d t) a b)
      (affineDiscreteEntryRate β (u' - d') d' a b) 0 := by
  rw [← entryDerivativeSum_eq]
  exact hasDerivAt_affineDiscreteMassReal_raw hβ hu hd hu0 hd0 a b
/-- Entrywise critical birth–death rates, including the zero-death boundary. -/
theorem hasDerivWithinAt_criticalDiscreteMass {β : ℝ} (hβ : 0 < β) (a b : ℕ) :
    HasDerivWithinAt (fun t : ℝ => affineDiscreteMass β 1 t.toNNReal a b)
      (if b = a then -(β + 2 * (a : ℝ)) else if b = a + 1 then (a : ℝ) + β
        else if b + 1 = a then (a : ℝ) else 0) (Ici 0) 0 := by
  have h := hasDerivAt_affineDiscreteMassReal hβ
    (u := fun _ => 1) (d := fun t => t) (u' := 0) (d' := 1)
    (hasDerivAt_const 0 1) (hasDerivAt_id 0) rfl rfl a b
  have hr : affineDiscreteEntryRate β (0 - 1) 1 a b =
      (if b = a then -(β + 2 * (a : ℝ)) else if b = a + 1 then (a : ℝ) + β
        else if b + 1 = a then (a : ℝ) else 0) := by
    unfold affineDiscreteEntryRate
    split_ifs <;> ring
  rw [hr] at h
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      affineDiscreteMass β 1 t.toNNReal a b = affineDiscreteMassReal β 1 t a b := by
    change affineDiscreteMassReal β 1 (t.toNNReal : ℝ) a b = affineDiscreteMassReal β 1 t a b
    rw [Real.coe_toNNReal t ht]
  exact h.hasDerivWithinAt.congr he (he 0 (by simp))

/-- Entrywise stationary birth–death rates: births `σ(a+β)`, deaths `(σ+1)a`. -/
theorem hasDerivWithinAt_stationaryDiscreteMass {β : ℝ} (hβ : 0 < β)
    (σ : ℝ≥0) (a b : ℕ) :
    HasDerivWithinAt (fun t : ℝ => affineDiscreteMass β (decay t.toNNReal)
      (σ * (1 - decay t.toNNReal)) a b)
      (if b = a then -((σ : ℝ) * ((a : ℝ) + β) + ((σ : ℝ) + 1) * (a : ℝ))
        else if b = a + 1 then (σ : ℝ) * ((a : ℝ) + β)
        else if b + 1 = a then ((σ : ℝ) + 1) * (a : ℝ) else 0) (Ici 0) 0 := by
  have hu : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hd : HasDerivAt (fun t : ℝ => (σ : ℝ) * (1 - Real.exp (-t))) (σ : ℝ) 0 := by
    simpa only [Pi.sub_apply, zero_sub, neg_neg, mul_one] using
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hu).const_mul (σ : ℝ)
  have h := hasDerivAt_affineDiscreteMassReal hβ hu hd (by simp) (by simp) a b
  have hr : affineDiscreteEntryRate β (-1 - (σ : ℝ)) (σ : ℝ) a b =
      (if b = a then -((σ : ℝ) * ((a : ℝ) + β) + ((σ : ℝ) + 1) * (a : ℝ))
        else if b = a + 1 then (σ : ℝ) * ((a : ℝ) + β)
        else if b + 1 = a then ((σ : ℝ) + 1) * (a : ℝ) else 0) := by
    unfold affineDiscreteEntryRate
    split_ifs <;> ring
  rw [hr] at h
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      affineDiscreteMass β (decay t.toNNReal) (σ * (1 - decay t.toNNReal)) a b =
        affineDiscreteMassReal β (Real.exp (-t)) ((σ : ℝ) * (1 - Real.exp (-t))) a b := by
    have hle : decay t.toNNReal ≤ 1 := by
      change Real.exp (-(t.toNNReal : ℝ)) ≤ 1
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.toNNReal.coe_nonneg)
    have hdec : (decay t.toNNReal : ℝ) = Real.exp (-t) := by
      change Real.exp (-(t.toNNReal : ℝ)) = Real.exp (-t)
      rw [Real.coe_toNNReal t ht]
    change affineDiscreteMassReal β (decay t.toNNReal : ℝ)
      ((σ * (1 - decay t.toNNReal) : ℝ≥0) : ℝ) a b = _
    rw [NNReal.coe_mul, NNReal.coe_sub hle, NNReal.coe_one, hdec]
  exact h.hasDerivWithinAt.congr he (he 0 (by simp))


end
end LeanGateway
