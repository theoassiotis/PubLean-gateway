module

public import LeanGateway.Chamber
public import ExactSolIPS.ContinuousAndreief

@[expose] public section

open MeasureTheory Set

namespace LeanGateway

private theorem chamber_eq_nonnegative_inter_monotone (n : ℕ) :
    closedChamber n =
      {x : Fin n → ℝ | Monotone x} ∩ (Set.univ.pi fun _ : Fin n => Ici (0 : ℝ)) := by
  ext x
  simp [closedChamber, Pi.le_def]

/-- Ordered Andréief for the gateway's closed chamber and its actual reference measure. -/
theorem chamber_andreief {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, IntegrableOn (fun z => f i z * g j z) (Ioi 0)) :
    Integrable (fun x : CChamber n => ExactSolIPS.andreiefIntegrand f g x.val)
      (chamberVolume n) ∧
    (∫ x : CChamber n, ExactSolIPS.andreiefIntegrand f g x.val ∂(chamberVolume n)) =
      (Matrix.of fun i j => ∫ z in Ioi (0 : ℝ), f i z * g j z).det := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hfg' : ∀ i j, Integrable (fun z => f i z * g j z) μ := fun i j =>
    (integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun z => f i z * g j z) (μ := volume) (b := 0)).mpr (hfg i j)
  have hPi : Measure.pi (fun _ : Fin n => μ) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ : Fin n => Ici (0 : ℝ)) := by
    exact (Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ))
      (fun _ : Fin n => Ici (0 : ℝ))).symm
  have hMono : MeasurableSet {x : Fin n → ℝ | Monotone x} := isClosed_monotone.measurableSet
  have hClosed : MeasurableSet (closedChamber n) := (isClosed_closedChamber n).measurableSet
  have hRestrict : (Measure.pi (fun _ : Fin n => μ)).restrict {x | Monotone x} =
      (volume : Measure (Fin n → ℝ)).restrict (closedChamber n) := by
    rw [hPi, Measure.restrict_restrict hMono, chamber_eq_nonnegative_inter_monotone]
  constructor
  · unfold chamberVolume
    apply (integrableOn_iff_comap_subtypeVal
      (f := ExactSolIPS.andreiefIntegrand f g) (μ := volume) hClosed).mp
    change Integrable _ ((volume : Measure (Fin n → ℝ)).restrict (closedChamber n))
    rw [← hRestrict]
    exact (ExactSolIPS.integrable_andreiefIntegrand μ f g hfg').integrableOn
  · rw [chamberVolume, integral_subtype_comap hClosed]
    change (∫ x, ExactSolIPS.andreiefIntegrand f g x
      ∂((volume : Measure (Fin n → ℝ)).restrict (closedChamber n))) = _
    rw [← hRestrict]
    have hCut : (∫ x in {x : Fin n → ℝ | StrictMono x}, ExactSolIPS.andreiefIntegrand f g x
        ∂(Measure.pi fun _ : Fin n => μ)) =
        ∫ x in {x : Fin n → ℝ | Monotone x}, ExactSolIPS.andreiefIntegrand f g x
        ∂(Measure.pi fun _ : Fin n => μ) := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMono
        (fun _ hx => (show StrictMono _ from hx).monotone)
      intro x hx
      exact ExactSolIPS.andreiefIntegrand_eq_zero_of_not_injective f g x
        (fun hi => hx.2 ((show Monotone x from hx.1).strictMono_of_injective hi))
    change (∫ x in {x : Fin n → ℝ | Monotone x}, ExactSolIPS.andreiefIntegrand f g x
      ∂(Measure.pi fun _ : Fin n => μ)) = _
    rw [← hCut, ExactSolIPS.integral_andreief_ordered μ f g hfg']
    congr 1
    ext i j
    exact integral_Ici_eq_integral_Ioi

end LeanGateway
