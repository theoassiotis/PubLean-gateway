module

public import LeanGateway.DiscreteScalar
public import LeanGateway.ScalarContinuous
public import LeanGateway.LaplaceUniqueness
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LeanGateway

noncomputable section

/-- Laplace transforms determine integrable nonnegative densities on the positive half-line. -/
theorem ae_eq_of_nonneg_density_laplace_eq {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hfn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hgn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g x)
    (he : ∀ s : ℝ, 0 ≤ s →
      (∫ x in Ioi (0 : ℝ), f x * Real.exp (-(s * x))) =
        ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(s * x))) :
    f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hfm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun x => ENNReal.ofReal (g x)) μ :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hff : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf hfn]
    exact ENNReal.ofReal_ne_top
  have hgf : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg hgn]
    exact ENNReal.ofReal_ne_top
  let := isFiniteMeasure_withDensity hff
  let := isFiniteMeasure_withDensity hgf
  have hsupp : ∀ᵐ x ∂μ, 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hx => hx.le)
  have hm := measure_eq_of_nonneg_laplace_eq
    ((withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (f x))).ae_le hsupp)
    ((withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (g x))).ae_le hsupp)
    (fun s hs => ?_)
  · have hae := (withDensity_eq_iff_of_sigmaFinite hfm hgm).mp hm
    filter_upwards [hae, hfn, hgn] with x hx hfx hgx
    exact (ENNReal.ofReal_eq_ofReal_iff hfx hgx).mp hx
  rw [integral_withDensity_eq_integral_toReal_smul₀ hfm
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) _,
    integral_withDensity_eq_integral_toReal_smul₀ hgm
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)) _]
  simp only [smul_eq_mul]
  have hfe : (fun x => (ENNReal.ofReal (f x)).toReal * Real.exp (-s * x)) =ᵐ[μ]
      (fun x => f x * Real.exp (-(s * x))) := by
    filter_upwards [hfn] with x hx
    rw [ENNReal.toReal_ofReal hx, neg_mul]
  have hge : (fun x => (ENNReal.ofReal (g x)).toReal * Real.exp (-s * x)) =ᵐ[μ]
      (fun x => g x * Real.exp (-(s * x))) := by
    filter_upwards [hgn] with x hx
    rw [ENNReal.toReal_ofReal hx, neg_mul]
  rw [integral_congr_ae hfe, integral_congr_ae hge]
  exact he s hs

/-- Laplace transform of the discrete-first gamma mixture. -/
theorem integral_discreteGammaMixture_laplace {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    (t : ℝ≥0) (a : ℕ) :
    (∫ y in Ioi (0 : ℝ), (∑' m, affineDiscreteMass β 1 t a m *
      gammaDensity ((m : ℝ) + β) y) * Real.exp (-(s * y))) =
      (1 + (1 + (t : ℝ)) * s) ^ (-β) *
        ((1 + (t : ℝ) * s) / (1 + (1 + (t : ℝ)) * s)) ^ a := by
  let F (m : ℕ) (y : ℝ) := affineDiscreteMass β 1 t a m *
    (gammaDensity (β + (m : ℝ)) y * Real.exp (-(s * y)))
  have hFi (m : ℕ) : IntegrableOn (F m) (Ioi 0) := by
    have hg : IntegrableOn (fun y => gammaDensity (β + (m : ℝ)) y * Real.exp (-(s * y))) (Ioi 0) := by
      simpa only [add_zero, Real.rpow_zero, mul_one] using
        (integrableOn_gammaDensity_rpow_exp (a := β + (m : ℝ)) (q := 0) (s := s)
          (by positivity) (by positivity))
    exact hg.const_mul _
  have hFn (m : ℕ) (y : ℝ) : 0 ≤ F m y := by
    exact mul_nonneg (affineDiscreteMass_nonneg hβ 1 t (by simp) a m)
      (mul_nonneg (gammaDensity_nonneg (by positivity) _) (Real.exp_pos _).le)
  have he (m : ℕ) : (∫ y in Ioi (0 : ℝ), F m y) =
      affineDiscreteMass β 1 t a m *
        (∫ y in Ioi (0 : ℝ), gammaDensity (β + (m : ℝ)) y * Real.exp (-(s * y))) := by
    exact integral_const_mul _ _
  have hsum := hasSum_criticalDiscrete_gamma_laplace hβ hs t a
  have hnorm : Summable (fun m => ∫ y in Ioi (0 : ℝ), ‖F m y‖) := by
    simpa only [Real.norm_of_nonneg (hFn _ _), he] using hsum.summable
  have htsum : (fun y => (∑' m, affineDiscreteMass β 1 t a m *
      gammaDensity ((m : ℝ) + β) y) * Real.exp (-(s * y))) = fun y => ∑' m, F m y := by
    funext y
    rw [← tsum_mul_right]
    apply tsum_congr
    intro m
    simp only [F, add_comm (m : ℝ) β]
    ring
  rw [htsum, ← integral_tsum_of_summable_integral_norm hFi hnorm, tsum_congr he]
  exact hsum.tsum_eq

theorem integrableOn_discreteGammaMixture {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) (a : ℕ) :
    IntegrableOn (fun y => ∑' m, affineDiscreteMass β 1 t a m * gammaDensity ((m : ℝ) + β) y)
      (Ioi 0) := by
  have h := integral_discreteGammaMixture_laplace hβ (s := 0) le_rfl t a
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, mul_zero, add_zero,
    Real.one_rpow, div_self (show (1 : ℝ) ≠ 0 by norm_num), one_pow] at h
  unfold IntegrableOn
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

theorem measurable_affineGammaDensity_uncurry (β : ℝ) (u v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => affineGammaDensity β u v p.1 p.2) := by
  unfold affineGammaDensity
  apply Measurable.tsum
  intro k
  have hp : Measurable (fun p : ℝ × ℝ => poissonMass ((((u / v : ℝ≥0) : ℝ)) * p.1) k) := by
    unfold poissonMass
    fun_prop
  exact (hp.mul ((measurable_gammaDensity ((k : ℝ) + β)).comp
    (measurable_snd.div_const (v : ℝ)))).div_const _

private theorem gamma_affine_product_nonneg {β : ℝ} (hβ : 0 < β) (u v : ℝ≥0)
    (a : ℕ) (z y : ℝ) :
    0 ≤ gammaDensity ((a : ℝ) + β) z * affineGammaDensity β u v z y := by
  by_cases hz : 0 ≤ z
  · exact mul_nonneg (gammaDensity_nonneg (by positivity) z) (affineGammaDensity_nonneg hβ u v hz y)
  · have hz' : ¬ 0 < z := by linarith
    simp [gammaDensity, hz']

theorem integrable_gamma_affine_product {β : ℝ} (hβ : 0 < β) {t : ℝ≥0} (ht : 0 < t) (a : ℕ) :
    Integrable (fun p : ℝ × ℝ => gammaDensity ((a : ℝ) + β) p.1 *
      affineGammaDensity β 1 t p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hm : Measurable (fun p : ℝ × ℝ => gammaDensity ((a : ℝ) + β) p.1 *
      affineGammaDensity β 1 t p.1 p.2) :=
    ((measurable_gammaDensity _).comp measurable_fst).mul (measurable_affineGammaDensity_uncurry _ _ _)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (integrableOn_affineGammaDensity hβ 1 ht hz.le).const_mul _
  · have hg : IntegrableOn (gammaDensity ((a : ℝ) + β)) (Ioi 0) := by
      simpa using integrableOn_gammaDensity_pow (show 0 < (a : ℝ) + β by positivity) 0
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hq : (∫ y in Ioi (0 : ℝ), affineGammaDensity β 1 t z y) = 1 := by
      simpa using integral_affineGammaDensity_laplace hβ 1 ht hz.le (s := 0) le_rfl
    simp only [Real.norm_of_nonneg (gamma_affine_product_nonneg hβ 1 t a z _),
      integral_const_mul, hq, mul_one]

private theorem integrable_gamma_affine_product_exp {β s : ℝ} (hβ : 0 < β)
    (hs : 0 ≤ s) {t : ℝ≥0} (ht : 0 < t) (a : ℕ) :
    Integrable (fun p : ℝ × ℝ => gammaDensity ((a : ℝ) + β) p.1 *
      affineGammaDensity β 1 t p.1 p.2 * Real.exp (-(s * p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h := integrable_gamma_affine_product hβ ht a
  refine h.mono' ?_ ?_
  · exact ((((measurable_gammaDensity _).comp measurable_fst).mul
      (measurable_affineGammaDensity_uncurry _ _ _)).mul
      (measurable_snd.const_mul s |>.neg.exp)).aestronglyMeasurable
  · have hy : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
        0 ≤ p.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)).mpr
      exact Filter.Eventually.of_forall (fun _ =>
        (ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => hy.le))
    filter_upwards [hy] with p hp
    have hn := gamma_affine_product_nonneg hβ 1 t a p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg hn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hn
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hp)))

/-- Laplace transform of the continuous-first gamma mixture. -/
theorem integral_gammaAffineMixture_laplace {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    {t : ℝ≥0} (ht : 0 < t) (a : ℕ) :
    (∫ y in Ioi (0 : ℝ), (∫ z in Ioi (0 : ℝ), gammaDensity ((a : ℝ) + β) z *
      affineGammaDensity β 1 t z y) * Real.exp (-(s * y))) =
      (1 + (1 + (t : ℝ)) * s) ^ (-β) *
        ((1 + (t : ℝ) * s) / (1 + (1 + (t : ℝ)) * s)) ^ a := by
  have hC : 0 < 1 + s * (t : ℝ) := by positivity
  have hB : 0 < 1 + (1 + (t : ℝ)) * s := by positivity
  have hq : 0 < 1 + s / (1 + s * (t : ℝ)) := by positivity
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), gammaDensity ((a : ℝ) + β) z *
        affineGammaDensity β 1 t z y * Real.exp (-(s * y)) := by
      simp only [integral_mul_const]
    _ = ∫ z in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), gammaDensity ((a : ℝ) + β) z *
        affineGammaDensity β 1 t z y * Real.exp (-(s * y)) :=
      (integral_integral_swap (integrable_gamma_affine_product_exp hβ hs ht a)).symm
    _ = (1 / (1 + s * (t : ℝ))) ^ β *
        (∫ z in Ioi (0 : ℝ), gammaDensity ((a : ℝ) + β) z *
          Real.exp (-((s / (1 + s * (t : ℝ))) * z))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      dsimp only
      rw [show (fun y => gammaDensity ((a : ℝ) + β) z * affineGammaDensity β 1 t z y *
          Real.exp (-(s * y))) = (fun y => gammaDensity ((a : ℝ) + β) z *
          (affineGammaDensity β 1 t z y * Real.exp (-(s * y)))) by funext y; ring,
        integral_const_mul, integral_affineGammaDensity_laplace hβ 1 ht hz.le hs]
      simp only [NNReal.coe_one, one_mul]
      rw [show -(z * s / (1 + s * (t : ℝ))) = -(s / (1 + s * (t : ℝ)) * z) by ring]
      ring
    _ = _ := by
      rw [integral_gammaDensity_laplace (show 0 < (a : ℝ) + β by positivity) hq]
      have hrat : 1 / (1 + s / (1 + s * (t : ℝ))) =
          (1 + s * (t : ℝ)) / (1 + (1 + (t : ℝ)) * s) := by
        field_simp
        ring
      have hrpos : 0 < (1 + s * (t : ℝ)) / (1 + (1 + (t : ℝ)) * s) := by positivity
      rw [hrat, add_comm (a : ℝ) β, Real.rpow_add hrpos, Real.rpow_natCast]
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) hrpos.le]
      have hc : (1 / (1 + s * (t : ℝ))) *
          ((1 + s * (t : ℝ)) / (1 + (1 + (t : ℝ)) * s)) =
          1 / (1 + (1 + (t : ℝ)) * s) := by field_simp
      rw [hc, one_div, Real.inv_rpow hB.le, ← Real.rpow_neg hB.le]
      congr 2
      ring


/-- Scalar reverse gateway identity, as equality of densities almost everywhere. -/
theorem scalar_reverse_ae {β : ℝ} (hβ : 0 < β) {t : ℝ≥0} (ht : 0 < t) (a : ℕ) :
    (fun y => ∑' m, affineDiscreteMass β 1 t a m * gammaDensity ((m : ℝ) + β) y) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
    (fun y => ∫ z in Ioi (0 : ℝ), gammaDensity ((a : ℝ) + β) z * affineGammaDensity β 1 t z y) := by
  apply ae_eq_of_nonneg_density_laplace_eq
    (integrableOn_discreteGammaMixture hβ t a)
    (integrable_gamma_affine_product hβ ht a).integral_prod_right
  · exact Filter.Eventually.of_forall (fun y => tsum_nonneg (fun m =>
      mul_nonneg (affineDiscreteMass_nonneg hβ 1 t (by simp) a m)
        (gammaDensity_nonneg (by positivity) y)))
  · exact Filter.Eventually.of_forall (fun y => integral_nonneg (fun z =>
      gamma_affine_product_nonneg hβ 1 t a z y))
  · intro s hs
    rw [integral_discreteGammaMixture_laplace hβ hs t a,
      integral_gammaAffineMixture_laplace hβ hs ht a]


end
end LeanGateway
