module

public import LeanGateway.ContinuousDeterminant

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace LeanGateway

/-- Strictly positive and collision-free configurations. -/
def InteriorChamber {n : ℕ} (x : CChamber n) : Prop :=
  CollisionFree x ∧ ∀ i, 0 < x.val i

theorem measurableSet_interiorChamber (n : ℕ) : MeasurableSet {x : CChamber n | InteriorChamber x} := by
  have hEq : {x : CChamber n | InteriorChamber x} =
      (⋂ i : Fin n, ⋂ j : Fin n, {x : CChamber n | i < j → x.val i < x.val j}) ∩
      (⋂ i : Fin n, {x : CChamber n | 0 < x.val i}) := by
    ext x
    simp [InteriorChamber, CollisionFree, StrictMono]
  rw [hEq]
  have hc (i : Fin n) : Continuous (fun x : CChamber n => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i < j
    · simpa only [hij, true_implies] using (isOpen_lt (hc i) (hc j)).measurableSet
    · simp [hij]
  · exact MeasurableSet.iInter fun i => (isOpen_lt continuous_const (hc i)).measurableSet

theorem interiorChamber_dilate {n : ℕ} {v : ℝ≥0} (hv : 0 < v) {x : CChamber n}
    (hx : InteriorChamber x) : InteriorChamber (dilate v x) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · exact mul_lt_mul_of_pos_left (hx.1 hij) (show (0 : ℝ) < v from hv)
  · exact mul_pos (show (0 : ℝ) < v from hv) (hx.2 i)

private theorem gammaLinkDensity_eq_zero_of_not_interior {n : ℕ} (β : ℝ) (y : DChamber n)
    (x : CChamber n) (hx : ¬ InteriorChamber x) : gammaLinkDensity β y x = 0 := by
  by_cases hStrict : CollisionFree x
  · have hZero : ∃ i, x.val i = 0 := by
      have hNot : ¬ ∀ i, 0 < x.val i := fun h => hx ⟨hStrict, h⟩
      push Not at hNot
      obtain ⟨i, hi⟩ := hNot
      exact ⟨i, le_antisymm hi (x.property.2 i)⟩
    obtain ⟨i, hi⟩ := hZero
    unfold gammaLinkDensity
    rw [Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp [gammaDensity, hi]), mul_zero]
  · have hn : ¬ Function.Injective x.val := fun h => hStrict (x.property.1.strictMono_of_injective h)
    have hz : vandermonde x.val = 0 :=
      Matrix.det_vandermonde_eq_zero_iff.mpr (Function.not_injective_iff.mp hn)
    simp [gammaLinkDensity, hz]

/-- The reverse gateway gives full mass to the open chamber. -/
theorem gammaLink_ae_interior {n : ℕ} (β : ℝ) (y : DChamber n) :
    ∀ᵐ x ∂gammaLink n β y, InteriorChamber x := by
  change ∀ᵐ x ∂(chamberVolume n).withDensity
    (fun x => ENNReal.ofReal (gammaLinkDensity β y x)), InteriorChamber x
  apply (ae_withDensity_iff
    (f := fun x => ENNReal.ofReal (gammaLinkDensity β y x))
    (ENNReal.measurable_ofReal.comp (measurable_gammaLinkDensity β y))).mpr
  exact Eventually.of_forall fun x h => by
    by_contra hx
    rw [gammaLinkDensity_eq_zero_of_not_interior β y x hx, ENNReal.ofReal_zero] at h
    exact h rfl

/-- Every positive-time continuous affine transition enters the open chamber,
including transitions started on collision or zero-coordinate faces. -/
theorem continuousAffine_ae_interior {n : ℕ} (β : ℝ) (u : ℝ≥0)
    {v : ℝ≥0} (hv : 0 < v) (x : CChamber n) :
    ∀ᵐ y ∂continuousAffine n β u v x, InteriorChamber y := by
  have hFirst : ∀ᵐ y ∂(gammaLink n β ∘ₖ poissonLinkScaled n (u / v)) x, InteriorChamber y :=
    Kernel.ae_comp_of_ae_ae (measurableSet_interiorChamber n)
      (Eventually.of_forall (gammaLink_ae_interior β))
  rw [continuousAffine, Kernel.comp_assoc]
  apply Kernel.ae_comp_of_ae_ae (measurableSet_interiorChamber n)
  filter_upwards [hFirst] with y hy
  change ∀ᵐ z ∂Kernel.deterministic (dilate v) (continuous_dilate v).measurable y, InteriorChamber z
  rw [Kernel.deterministic_apply]
  exact (ae_dirac_iff (measurableSet_interiorChamber n)).mpr (interiorChamber_dilate hv hy)

end LeanGateway
