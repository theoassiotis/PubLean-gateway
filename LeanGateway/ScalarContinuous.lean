module

public import LeanGateway.ScalarLaws
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace LeanGateway

noncomputable section

private theorem scaledGamma_exp_as_dilate (a s : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    gammaDensity a (y / v) / v * Real.exp (-(s * y)) =
      (gammaDensity a (v⁻¹ * y) * Real.exp (-((s * v) * (v⁻¹ * y)))) / v := by
  rw [show y / v = v⁻¹ * y by rw [div_eq_mul_inv, mul_comm],
    show (s * v) * (v⁻¹ * y) = s * y by
    rw [mul_assoc, ← mul_assoc v, mul_inv_cancel₀ hv.ne', one_mul]]
  ring

theorem integrableOn_scaledGamma_exp {a s v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hs : 0 < 1 + s * v) :
    IntegrableOn (fun y => gammaDensity a (y / v) / v * Real.exp (-(s * y))) (Ioi 0) := by
  let f (x : ℝ) := gammaDensity a x * Real.exp (-((s * v) * x))
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [f, add_zero, Real.rpow_zero, mul_one] using
      (integrableOn_gammaDensity_rpow_exp (a := a) (q := 0) (s := s * v) (by simpa) hs)
  have h : IntegrableOn (fun x => f (v⁻¹ * x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 (inv_pos.mpr hv)).mpr (by simpa using hf)
  simp_rw [scaledGamma_exp_as_dilate a s hv]
  exact h.div_const v

/-- Laplace transform of the gamma density after spatial dilation. -/
theorem integral_scaledGamma_exp {a s v : ℝ} (ha : 0 < a) (hv : 0 < v) (hs : 0 < 1 + s * v) :
    (∫ y in Ioi (0 : ℝ), gammaDensity a (y / v) / v * Real.exp (-(s * y))) =
      (1 / (1 + s * v)) ^ a := by
  let f (x : ℝ) := gammaDensity a x * Real.exp (-((s * v) * x))
  simp_rw [scaledGamma_exp_as_dilate a s hv]
  rw [integral_div]
  change (∫ y in Ioi (0 : ℝ), f (v⁻¹ * y)) / v = _
  rw [integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hv), inv_inv, mul_zero,
    smul_eq_mul, mul_div_cancel_left₀ _ hv.ne']
  exact integral_gammaDensity_laplace ha hs

theorem affineGammaDensity_nonneg {β : ℝ} (hβ : 0 < β) (u v : ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ affineGammaDensity β u v x y := by
  exact tsum_nonneg fun k => div_nonneg (mul_nonneg
    (poissonMass_nonneg (by positivity) k) (gammaDensity_nonneg (by positivity) _)) v.property

theorem measurable_affineGammaDensity (β : ℝ) (u v : ℝ≥0) (x : ℝ) :
    Measurable (affineGammaDensity β u v x) :=
  Measurable.tsum fun k => ((measurable_gammaDensity ((k : ℝ) + β)).comp
    (measurable_id'.div_const (v : ℝ))).const_mul
    (poissonMass (((u / v : ℝ≥0) : ℝ) * x) k) |>.div_const _

private theorem hasSum_poissonMass_mul_gammaLaplace (rate β r : ℝ) (hr : 0 < r) :
    HasSum (fun k : ℕ => poissonMass rate k * r ^ ((k : ℝ) + β))
      (r ^ β * Real.exp (rate * (r - 1))) := by
  convert (hasSum_poissonMass_mul_pow rate r).mul_left (r ^ β) using 1
  funext k
  rw [Real.rpow_add hr, Real.rpow_natCast]
  ring

/-- The one-particle affine transition law has the squared-Bessel/Laguerre
Laplace transform, in the normalization of (4) and (14). -/
theorem integral_affineGammaDensity_laplace {β x s : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (∫ y in Ioi (0 : ℝ), affineGammaDensity β u v x y * Real.exp (-(s * y))) =
      (1 / (1 + s * (v : ℝ))) ^ β * Real.exp (-((u : ℝ) * x * s / (1 + s * (v : ℝ)))) := by
  let rate : ℝ := (((u / v : ℝ≥0) : ℝ) * x)
  let r : ℝ := 1 / (1 + s * (v : ℝ))
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  have hr' : 0 < 1 + s * (v : ℝ) := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let F (k : ℕ) (y : ℝ) := poissonMass rate k *
    (gammaDensity ((k : ℝ) + β) (y / (v : ℝ)) / (v : ℝ) * Real.exp (-(s * y)))
  have hFi (k : ℕ) : IntegrableOn (F k) (Ioi 0) :=
    (integrableOn_scaledGamma_exp (by positivity) hv hr').const_mul _
  have hFnonneg (k : ℕ) (y : ℝ) : 0 ≤ F k y := by
    exact mul_nonneg (poissonMass_nonneg hrate k)
      (mul_nonneg (div_nonneg (gammaDensity_nonneg (by positivity) _) v.property)
        (Real.exp_pos _).le)
  have he (k : ℕ) : (∫ y in Ioi (0 : ℝ), F k y) =
      poissonMass rate k * r ^ ((k : ℝ) + β) := by
    simp only [F, integral_const_mul, r]
    rw [integral_scaledGamma_exp (a := (k : ℝ) + β) (by positivity)
      (show 0 < (v : ℝ) from hv) hr']
  have hsum := hasSum_poissonMass_mul_gammaLaplace rate β r hr
  have hnorm : Summable fun k => ∫ y in Ioi (0 : ℝ), ‖F k y‖ := by
    simpa only [Real.norm_of_nonneg (hFnonneg _ _), he] using hsum.summable
  have htsum : (fun y => affineGammaDensity β u v x y * Real.exp (-(s * y))) =
      fun y => ∑' k, F k y := by
    funext y
    rw [affineGammaDensity, ← tsum_mul_right]
    exact tsum_congr fun k => by simp only [F, rate]; ring
  simp_rw [htsum]
  rw [← integral_tsum_of_summable_integral_norm hFi hnorm, tsum_congr he, hsum.tsum_eq]
  congr 2
  dsimp [rate, r]
  field_simp [(show (v : ℝ) ≠ 0 from ne_of_gt hv), hr'.ne']
  ring

theorem integrableOn_affineGammaDensity {β x : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) (hx : 0 ≤ x) :
    IntegrableOn (affineGammaDensity β u v x) (Ioi 0) := by
  have h := integral_affineGammaDensity_laplace hβ u hv hx (s := 0) le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, div_one, Real.one_rpow,
    mul_zero] at h
  unfold IntegrableOn
  by_contra hInt
  rw [integral_undef hInt] at h
  exact zero_ne_one h

end

end LeanGateway
