module

public import LeanGateway.DiscreteScalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators NNReal

namespace LeanGateway

/-- Differentiating the affine PGF identifies its birth and death coefficients. -/
theorem hasDerivAt_affineDiscretePGF (β z : ℝ) (a : ℕ)
    {u d : ℝ → ℝ} {u' d' : ℝ} (hu : HasDerivAt u u' 0) (hd : HasDerivAt d d' 0)
    (hu0 : u 0 = 1) (hd0 : d 0 = 0) :
    HasDerivAt (fun t => (1 + d t * (1 - z)) ^ (-β) *
      (1 - u t * (1 - z) / (1 + d t * (1 - z))) ^ a)
      (d' * ((a : ℝ) + β) * (z ^ (a + 1) - z ^ a) +
        (d' - u') * (a : ℝ) * (z ^ (a - 1) - z ^ a)) 0 := by
  have hA : HasDerivAt (fun t => 1 + d t * (1 - z)) (d' * (1 - z)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hd.mul_const (1 - z)) using 1
    ring
  have hP := hA.rpow_const (p := -β) (Or.inl (by simp [hd0]))
  have hB := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hu.mul_const (1 - z)).div hA (by simp [hd0]))
  have h := hP.mul (hB.pow a)
  simp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply,
    hu0, hd0, zero_mul, add_zero, one_mul, div_one, Real.one_rpow,
    mul_one, sub_sub_cancel, one_pow, zero_sub] at h
  convert h using 1
  cases a with
  | zero => simp; ring
  | succ a => simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]; ring

/-- The right derivative of the actual critical transition PGF has birth rate
`a + β` and death rate `a`, as in (6). -/
theorem hasDerivWithinAt_criticalDiscretePGF {β z : ℝ} (hβ : 0 < β)
    (a : ℕ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasDerivWithinAt
      (fun t : ℝ => ∑' b, affineDiscreteMass β 1 t.toNNReal a b * z ^ b)
      (((a : ℝ) + β) * (z ^ (a + 1) - z ^ a) +
        (a : ℝ) * (z ^ (a - 1) - z ^ a)) (Ici 0) 0 := by
  have h := hasDerivAt_affineDiscretePGF β z a
    (u := fun _ => 1) (d := fun t => t) (u' := 0) (d' := 1)
    (hasDerivAt_const 0 1) (hasDerivAt_id 0) rfl rfl
  simp only [one_mul, sub_zero] at h
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      (∑' b, affineDiscreteMass β 1 t.toNNReal a b * z ^ b) =
        (1 + t * (1 - z)) ^ (-β) * (1 - (1 - z) / (1 + t * (1 - z))) ^ a := by
    rw [(hasSum_affineDiscreteMass_mul_pow hβ 1 t.toNNReal a hz hz').tsum_eq]
    simp only [NNReal.coe_one, Real.coe_toNNReal t ht, one_mul]
  exact h.hasDerivWithinAt.congr he (he 0 (by simp))

/-- The stationary PGF derivative has birth rate `σ(a + β)` and death rate
`(σ + 1)a`, as in (17). -/
theorem hasDerivWithinAt_stationaryDiscretePGF {β z : ℝ} (hβ : 0 < β)
    (σ : ℝ≥0) (a : ℕ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasDerivWithinAt
      (fun t : ℝ => ∑' b, affineDiscreteMass β (decay t.toNNReal)
        (σ * (1 - decay t.toNNReal)) a b * z ^ b)
      ((σ : ℝ) * ((a : ℝ) + β) * (z ^ (a + 1) - z ^ a) +
        ((σ : ℝ) + 1) * (a : ℝ) * (z ^ (a - 1) - z ^ a)) (Ici 0) 0 := by
  have hu : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hd : HasDerivAt (fun t : ℝ => (σ : ℝ) * (1 - Real.exp (-t))) (σ : ℝ) 0 := by
    simpa only [Pi.sub_apply, zero_sub, neg_neg, mul_one] using
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hu).const_mul (σ : ℝ)
  have h := hasDerivAt_affineDiscretePGF β z a hu hd (by simp) (by simp)
  simp only [sub_neg_eq_add] at h
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      (∑' b, affineDiscreteMass β (decay t.toNNReal) (σ * (1 - decay t.toNNReal)) a b * z ^ b) =
        (1 + (σ : ℝ) * (1 - Real.exp (-t)) * (1 - z)) ^ (-β) *
          (1 - Real.exp (-t) * (1 - z) /
            (1 + (σ : ℝ) * (1 - Real.exp (-t)) * (1 - z))) ^ a := by
    have hle : decay t.toNNReal ≤ 1 := by
      change Real.exp (-(t.toNNReal : ℝ)) ≤ 1
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.toNNReal.coe_nonneg)
    have hdec : (decay t.toNNReal : ℝ) = Real.exp (-t) := by
      change Real.exp (-(t.toNNReal : ℝ)) = Real.exp (-t)
      rw [Real.coe_toNNReal t ht]
    rw [(hasSum_affineDiscreteMass_mul_pow hβ (decay t.toNNReal)
      (σ * (1 - decay t.toNNReal)) a hz hz').tsum_eq]
    simp only [NNReal.coe_mul, NNReal.coe_sub hle, NNReal.coe_one, hdec]
  exact h.hasDerivWithinAt.congr he (he 0 (by simp))

end LeanGateway
