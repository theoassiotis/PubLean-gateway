module

public import LeanGateway.PoissonBoundary

@[expose] public section

namespace LeanGateway

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem scale_preimage_closedChamber {n : ℕ} (σ : ℝ≥0) (hσ : 0 < σ) :
    (fun x : Fin n → ℝ => fun i => (σ : ℝ) * x i) ⁻¹' closedChamber n = closedChamber n := by
  have hs : (0 : ℝ) < σ := hσ
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact (mul_le_mul_iff_right₀ hs).mp (hx.1 hij)
    · intro i
      exact (mul_le_mul_iff_right₀ hs).mp (by simpa using hx.2 i)
  · intro hx
    exact ⟨fun i j hij => mul_le_mul_of_nonneg_left (hx.1 hij) σ.property,
      fun i => mul_nonneg σ.property (hx.2 i)⟩

/-- Positive dilation of coordinate Lebesgue measure has Jacobian `σ^(-n)`. -/
theorem map_scale_volume_pi (n : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) :
    Measure.map (fun x : Fin n → ℝ => fun i => (σ : ℝ) * x i) volume =
      (ENNReal.ofReal ((σ : ℝ) ^ n))⁻¹ • (volume : Measure (Fin n → ℝ)) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (σ : ℝ) • LinearMap.id
  have hs : (0 : ℝ) < σ := hσ
  have hdet : LinearMap.det L = (σ : ℝ) ^ n := by simp [L, LinearMap.det_smul]
  have hz : LinearMap.det L ≠ 0 := hdet ▸ (pow_pos hs n).ne'
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hz
  simp only [hdet, abs_of_pos (inv_pos.mpr (pow_pos hs n)),
    ENNReal.ofReal_inv_of_pos (pow_pos hs n)] at h
  exact h

/-- The restricted chamber volume transforms by the same positive dilation Jacobian. -/
theorem map_dilate_chamberVolume (n : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) :
    Measure.map (dilate σ) (chamberVolume n) =
      (ENNReal.ofReal ((σ : ℝ) ^ n))⁻¹ • chamberVolume n := by
  let inclusion : CChamber n → (Fin n → ℝ) := Subtype.val
  have hincl : MeasurableEmbedding inclusion :=
    MeasurableEmbedding.subtype_coe (isClosed_closedChamber n).measurableSet
  apply hincl.map_injective
  rw [Measure.map_map measurable_subtype_coe (continuous_dilate σ).measurable]
  have hcomp : inclusion ∘ dilate σ =
      (fun x : Fin n → ℝ => fun i => (σ : ℝ) * x i) ∘ inclusion := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_subtype_coe,
    show Measure.map inclusion (chamberVolume n) = volume.restrict (closedChamber n)
      from chamberVolume_map n]
  have hrest : Measure.map (fun x : Fin n → ℝ => fun i => (σ : ℝ) * x i)
      (volume.restrict (closedChamber n)) =
        (Measure.map (fun x : Fin n → ℝ => fun i => (σ : ℝ) * x i) volume).restrict
          (closedChamber n) := by
    rw [Measure.restrict_map (by fun_prop) (isClosed_closedChamber n).measurableSet,
      scale_preimage_closedChamber σ hσ]
  rw [hrest, map_scale_volume_pi n σ hσ, Measure.restrict_smul,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    show Measure.map inclusion (chamberVolume n) = volume.restrict (closedChamber n)
      from chamberVolume_map n]


/-- Pushforward of a chamber density under positive dilation, with the exact Jacobian. -/
theorem map_dilate_withDensity {n : ℕ} (σ : ℝ≥0) (hσ : 0 < σ)
    (f : CChamber n → ℝ≥0∞) (hf : Measurable f) :
    Measure.map (dilate σ) ((chamberVolume n).withDensity f) =
      (chamberVolume n).withDensity (fun y =>
        (ENNReal.ofReal ((σ : ℝ) ^ n))⁻¹ * f (dilate σ⁻¹ y)) := by
  let e := (dilateHomeomorph (n := n) σ hσ).toMeasurableEquiv
  have he : Measure.map e ((chamberVolume n).withDensity f) =
      (Measure.map e (chamberVolume n)).withDensity (fun y => f (e.symm y)) := by
    apply Measure.ext
    intro S hS
    rw [Measure.map_apply e.measurable hS,
      withDensity_apply _ (e.measurable hS), withDensity_apply _ hS,
      setLIntegral_map (f := fun y => f (e.symm y)) hS (hf.comp e.symm.measurable) e.measurable]
    simp only [e.symm_apply_apply]
  change Measure.map (dilate σ) ((chamberVolume n).withDensity f) =
    (Measure.map (dilate σ) (chamberVolume n)).withDensity (fun y => f (dilate σ⁻¹ y)) at he
  rw [he, map_dilate_chamberVolume n σ hσ, withDensity_smul_measure]
  convert (withDensity_smul (μ := chamberVolume n) (ENNReal.ofReal ((σ : ℝ) ^ n))⁻¹
      (f := fun y => f (dilate σ⁻¹ y)) (hf.comp (continuous_dilate σ⁻¹).measurable)).symm using 1

/-- Real-valued density form of the chamber dilation Jacobian. -/
theorem map_dilate_withDensity_ofReal {n : ℕ} (σ : ℝ≥0) (hσ : 0 < σ)
    (f : CChamber n → ℝ) (hf : Measurable f) :
    Measure.map (dilate σ) ((chamberVolume n).withDensity (fun x => ENNReal.ofReal (f x))) =
      (chamberVolume n).withDensity (fun y =>
        ENNReal.ofReal (((σ : ℝ) ^ n)⁻¹ * f (dilate σ⁻¹ y))) := by
  rw [map_dilate_withDensity σ hσ (fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hf)]
  congr 1
  funext y
  rw [ENNReal.ofReal_mul (p := ((σ : ℝ) ^ n)⁻¹) (q := f (dilate σ⁻¹ y))
      (inv_nonneg.mpr (pow_nonneg σ.property n)),
    ENNReal.ofReal_inv_of_pos (x := (σ : ℝ) ^ n) (pow_pos (show (0 : ℝ) < σ from hσ) n)]

end
end LeanGateway
