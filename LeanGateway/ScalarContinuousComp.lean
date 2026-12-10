module

public import LeanGateway.ScalarReverse

@[expose] public section

namespace LeanGateway

open MeasureTheory Set
open scoped NNReal
noncomputable section

/-- The scalar representative vanishes on nonpositive target sites. -/
theorem affineGammaDensity_eq_zero_of_target_nonpos (β : ℝ) (u v : ℝ≥0)
    (x : ℝ) {y : ℝ} (hy : y ≤ 0) : affineGammaDensity β u v x y = 0 := by
  have ha : ¬0 < y / (v : ℝ) := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hy v.coe_nonneg)
  simp [affineGammaDensity, gammaDensity, ha]

private theorem affineGammaDensity_product_nonneg {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x)
    (u₁ v₁ u₂ v₂ : ℝ≥0) (z y : ℝ) :
    0 ≤ affineGammaDensity β u₁ v₁ x z * affineGammaDensity β u₂ v₂ z y := by
  by_cases hz : 0 ≤ z
  · exact mul_nonneg (affineGammaDensity_nonneg hβ u₁ v₁ hx z)
      (affineGammaDensity_nonneg hβ u₂ v₂ hz y)
  · rw [affineGammaDensity_eq_zero_of_target_nonpos β u₁ v₁ x (le_of_not_ge hz), zero_mul]

/-- Absolute integrability of two successive scalar affine densities. -/
theorem integrable_affineGammaDensity_product {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x)
    (u₁ u₂ : ℝ≥0) {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Integrable (fun p : ℝ × ℝ => affineGammaDensity β u₁ v₁ x p.1 *
      affineGammaDensity β u₂ v₂ p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : Measurable (fun p : ℝ × ℝ => affineGammaDensity β u₁ v₁ x p.1 *
      affineGammaDensity β u₂ v₂ p.1 p.2) :=
    ((measurable_affineGammaDensity β u₁ v₁ x).comp measurable_fst).mul
      (measurable_affineGammaDensity_uncurry β u₂ v₂)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (integrableOn_affineGammaDensity hβ u₂ hv₂ hz.le).const_mul _
  · apply (integrableOn_affineGammaDensity hβ u₁ hv₁ hx).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hq : (∫ y in Ioi (0 : ℝ), affineGammaDensity β u₂ v₂ z y) = 1 := by
      simpa using integral_affineGammaDensity_laplace hβ u₂ hv₂ hz.le (s := 0) le_rfl
    simp only [Real.norm_of_nonneg (affineGammaDensity_product_nonneg hβ hx u₁ v₁ u₂ v₂ z _),
      integral_const_mul, hq, mul_one]

private theorem integrable_affineGammaDensity_product_exp {β x s : ℝ} (hβ : 0 < β)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (u₁ u₂ : ℝ≥0) {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Integrable (fun p : ℝ × ℝ => affineGammaDensity β u₁ v₁ x p.1 *
      affineGammaDensity β u₂ v₂ p.1 p.2 * Real.exp (-(s * p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine (integrable_affineGammaDensity_product hβ hx u₁ u₂ hv₁ hv₂).mono' ?_ ?_
  · exact ((((measurable_affineGammaDensity β u₁ v₁ x).comp measurable_fst).mul
      (measurable_affineGammaDensity_uncurry β u₂ v₂)).mul
      (measurable_snd.const_mul s |>.neg.exp)).aestronglyMeasurable
  · have hy : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))), 0 ≤ p.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)).mpr
      exact Filter.Eventually.of_forall fun _ =>
        (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hy.le
    filter_upwards [hy] with p hp
    have hn := affineGammaDensity_product_nonneg hβ hx u₁ v₁ u₂ v₂ p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg hn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hn
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hp)))

/-- Laplace transform of the iterated affine scalar density. -/
theorem integral_affineGammaDensity_comp_laplace {β x s : ℝ} (hβ : 0 < β)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (u₁ u₂ : ℝ≥0) {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (∫ y in Ioi (0 : ℝ), (∫ z in Ioi (0 : ℝ), affineGammaDensity β u₁ v₁ x z *
      affineGammaDensity β u₂ v₂ z y) * Real.exp (-(s * y))) =
      (1 / (1 + s * (v₂ + u₂ * v₁ : ℝ≥0))) ^ β *
        Real.exp (-(((u₂ * u₁ : ℝ≥0) : ℝ) * x * s /
          (1 + s * (v₂ + u₂ * v₁ : ℝ≥0)))) := by
  let r : ℝ := (u₂ : ℝ) * s / (1 + s * (v₂ : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hA : 0 < 1 + s * (v₂ : ℝ) := by positivity
  have hB : 0 < 1 + r * (v₁ : ℝ) := by positivity
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), affineGammaDensity β u₁ v₁ x z *
        affineGammaDensity β u₂ v₂ z y * Real.exp (-(s * y)) := by
      simp only [integral_mul_const]
    _ = ∫ z in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), affineGammaDensity β u₁ v₁ x z *
        affineGammaDensity β u₂ v₂ z y * Real.exp (-(s * y)) :=
      (integral_integral_swap (integrable_affineGammaDensity_product_exp hβ hx hs u₁ u₂ hv₁ hv₂)).symm
    _ = (1 / (1 + s * (v₂ : ℝ))) ^ β *
        (∫ z in Ioi (0 : ℝ), affineGammaDensity β u₁ v₁ x z * Real.exp (-(r * z))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      dsimp only
      rw [show (fun y => affineGammaDensity β u₁ v₁ x z *
          affineGammaDensity β u₂ v₂ z y * Real.exp (-(s * y))) =
          (fun y => affineGammaDensity β u₁ v₁ x z *
            (affineGammaDensity β u₂ v₂ z y * Real.exp (-(s * y)))) by funext y; ring,
        integral_const_mul, integral_affineGammaDensity_laplace hβ u₂ hv₂ hz.le hs]
      have he : -((u₂ : ℝ) * z * s / (1 + s * (v₂ : ℝ))) = -(r * z) := by
        dsimp only [r]
        ring
      rw [he]
      ring
    _ = _ := by
      rw [integral_affineGammaDensity_laplace hβ u₁ hv₁ hx hr, ← mul_assoc,
        ← Real.mul_rpow (by positivity) (by positivity)]
      have hbase : (1 / (1 + s * (v₂ : ℝ))) * (1 / (1 + r * (v₁ : ℝ))) =
          1 / (1 + s * (v₂ + u₂ * v₁ : ℝ≥0)) := by
        dsimp [r]
        field_simp
        ring
      rw [hbase]
      congr 2
      dsimp [r]
      field_simp
      ring

/-- Scalar affine Chapman–Kolmogorov, independently obtained from Laplace uniqueness. -/
theorem affineGammaDensity_comp_ae {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x)
    (u₁ u₂ : ℝ≥0) {v₁ v₂ : ℝ≥0} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (fun y => ∫ z in Ioi (0 : ℝ), affineGammaDensity β u₁ v₁ x z *
      affineGammaDensity β u₂ v₂ z y) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      affineGammaDensity β (u₂ * u₁) (v₂ + u₂ * v₁) x := by
  apply ae_eq_of_nonneg_density_laplace_eq
    (integrable_affineGammaDensity_product hβ hx u₁ u₂ hv₁ hv₂).integral_prod_right
    (integrableOn_affineGammaDensity hβ (u₂ * u₁) (by positivity) hx)
  · exact Filter.Eventually.of_forall fun y => integral_nonneg fun z =>
      affineGammaDensity_product_nonneg hβ hx u₁ v₁ u₂ v₂ z y
  · exact Filter.Eventually.of_forall (affineGammaDensity_nonneg hβ _ _ hx)
  · intro s hs
    rw [integral_affineGammaDensity_comp_laplace hβ hx hs u₁ u₂ hv₁ hv₂,
      integral_affineGammaDensity_laplace hβ (u₂ * u₁) (by positivity) hx hs]

end
end LeanGateway
