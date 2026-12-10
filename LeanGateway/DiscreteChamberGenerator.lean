module

public import LeanGateway.DiscreteEntryGenerator

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators NNReal
namespace LeanGateway
noncomputable section

/-- Finite determinant derivative obtained by changing one entry in each permutation product. -/
def determinantEntryDerivative {n : ℕ} (q : ℕ → ℕ → ℝ) (x y : DChamber n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if y.val j = x.val (σ j) then (1 : ℝ) else 0) *
      q (x.val (σ i)) (y.val i)

private theorem hasDerivWithinAt_det_identity {n : ℕ}
    (p : ℝ → ℕ → ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (hp : ∀ a b, HasDerivWithinAt (fun t => p t a b) (q a b) (Ici 0) 0)
    (hp0 : ∀ a b, p 0 a b = if b = a then 1 else 0) (x y : DChamber n) :
    HasDerivWithinAt (fun t => (Matrix.of fun i j : Fin n => p t (x.val i) (y.val j)).det)
      (determinantEntryDerivative q x y) (Ici 0) 0 := by
  have hprod (σ : Equiv.Perm (Fin n)) := HasDerivWithinAt.fun_finsetProd
    (u := Finset.univ) (fun i _ => hp (x.val (σ i)) (y.val i))
  simp only [hp0, smul_eq_mul] at hprod
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun σ _ => (hprod σ).const_mul (((Equiv.Perm.sign σ : ℤ) : ℝ)))
  convert hsum using 1
  · funext t
    rw [Matrix.det_apply']
    rfl
  · rfl

def criticalScalarEntryRate (β : ℝ) (a b : ℕ) : ℝ :=
  if b = a then -(β + 2 * (a : ℝ)) else if b = a + 1 then (a : ℝ) + β
    else if b + 1 = a then (a : ℝ) else 0

def stationaryScalarEntryRate (β σ : ℝ) (a b : ℕ) : ℝ :=
  if b = a then -(σ * ((a : ℝ) + β) + (σ + 1) * (a : ℝ))
    else if b = a + 1 then σ * ((a : ℝ) + β)
    else if b + 1 = a then (σ + 1) * (a : ℝ) else 0

/-- Exact finite permutation formula for the critical ordered determinant generator. -/
theorem hasDerivWithinAt_criticalDiscreteAffineDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : DChamber n) :
    HasDerivWithinAt (fun t : ℝ => discreteAffineDensity β 1 t.toNNReal x y)
      (vandermonde (dReal y) / vandermonde (dReal x) *
        determinantEntryDerivative (criticalScalarEntryRate β) x y) (Ici 0) 0 := by
  have hd := hasDerivWithinAt_det_identity
    (fun t a b => affineDiscreteMass β 1 t.toNNReal a b) (criticalScalarEntryRate β)
    (fun a b => hasDerivWithinAt_criticalDiscreteMass hβ a b)
    (fun a b => by simpa using affineDiscreteMass_identity hβ a b) x y
  have h := hd.const_mul (vandermonde (dReal y) / vandermonde (dReal x))
  convert h using 1
  funext t
  simp only [discreteAffineDensity, NNReal.coe_one, one_pow, inv_one, one_mul]

/-- Exact finite formula for the stationary ordered generator. The first term
is the derivative of the Vandermonde eigenvalue attenuation. -/
theorem hasDerivWithinAt_stationaryDiscreteAffineDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (σ : ℝ≥0) (x y : DChamber n) :
    HasDerivWithinAt (fun t : ℝ => discreteAffineDensity β (decay t.toNNReal)
      (σ * (1 - decay t.toNNReal)) x y)
      (vandermonde (dReal y) / vandermonde (dReal x) *
        ((degree n : ℝ) * (Matrix.of fun i j : Fin n =>
          if y.val j = x.val i then (1 : ℝ) else 0).det +
          determinantEntryDerivative (stationaryScalarEntryRate β σ) x y)) (Ici 0) 0 := by
  have hdec0 : decay 0 = 1 := by
    apply NNReal.eq
    change Real.exp (-0) = 1
    simp
  have hp0 (a b : ℕ) : affineDiscreteMass β (decay (Real.toNNReal 0))
      (σ * (1 - decay (Real.toNNReal 0))) a b = if b = a then 1 else 0 := by
    simpa only [Real.toNNReal_zero, hdec0, tsub_self, mul_zero] using affineDiscreteMass_identity hβ a b
  have hd := hasDerivWithinAt_det_identity
    (fun t a b => affineDiscreteMass β (decay t.toNNReal) (σ * (1 - decay t.toNNReal)) a b)
    (stationaryScalarEntryRate β σ)
    (fun a b => hasDerivWithinAt_stationaryDiscreteMass hβ σ a b) hp0 x y
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hr : HasDerivAt (fun t : ℝ => (Real.exp (-t) ^ degree n)⁻¹) (degree n : ℝ) 0 := by
    convert ((he.pow (degree n)).inv (by simp)) using 1
    simp
  have hA : HasDerivWithinAt (fun t : ℝ => ((decay t.toNNReal : ℝ) ^ degree n)⁻¹)
      (degree n : ℝ) (Ici 0) 0 := by
    have heq (t : ℝ) (ht : t ∈ Ici 0) :
        ((decay t.toNNReal : ℝ) ^ degree n)⁻¹ = (Real.exp (-t) ^ degree n)⁻¹ := by
      change ((Real.exp (-(t.toNNReal : ℝ))) ^ degree n)⁻¹ = _
      rw [Real.coe_toNNReal t ht]
    exact hr.hasDerivWithinAt.congr heq (heq 0 (by simp))
  have h := (hA.mul hd).const_mul (vandermonde (dReal y) / vandermonde (dReal x))
  simp only [Pi.mul_apply, Real.toNNReal_zero, hdec0, tsub_self, mul_zero,
    affineDiscreteMass_identity hβ, NNReal.coe_one, one_pow, inv_one, one_mul] at h
  convert h using 1
  · funext t
    unfold discreteAffineDensity
    ring

end
end LeanGateway
