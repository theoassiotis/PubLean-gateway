module

public import LeanGateway.ScalarContinuous
public import LeanGateway.DiscreteScalar

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace LeanGateway

theorem continuous_poissonMass (m : ℕ) : Continuous (fun x => poissonMass x m) :=
  ((Real.continuous_exp.comp continuous_id.neg).mul (continuous_id.pow _)).div_const _

theorem poissonMass_le_one {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : poissonMass x m ≤ 1 := by
  rw [← (hasSum_poissonMass x).tsum_eq]
  exact (hasSum_poissonMass x).summable.le_tsum m (fun i _ => poissonMass_nonneg hx i)

theorem integrableOn_affineGammaDensity_poissonMass {β x : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) (hx : 0 ≤ x) (σ : ℝ≥0) (m : ℕ) :
    IntegrableOn (fun y => affineGammaDensity β u v x y * poissonMass ((σ : ℝ) * y) m) (Ioi 0) := by
  refine (integrableOn_affineGammaDensity hβ u hv hx).mono' ?_ ?_
  · exact ((measurable_affineGammaDensity β u v x).mul
      ((continuous_poissonMass m).comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    have hq := affineGammaDensity_nonneg hβ u v hx y
    have hp : 0 ≤ (σ : ℝ) * y := mul_nonneg σ.property (le_of_lt (show 0 < y from hy))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (poissonMass_nonneg hp m))]
    exact mul_le_of_le_one_right hq (poissonMass_le_one hp m)

private theorem hasSum_affineGammaDensity_poissonMass_mul_pow {β x z : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) (hx : 0 ≤ x) (σ : ℝ≥0)
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    HasSum (fun m => (∫ y in Ioi (0 : ℝ),
      affineGammaDensity β u v x y * poissonMass ((σ : ℝ) * y) m) * z ^ m)
      ((1 + (σ : ℝ) * (v : ℝ) * (1 - z)) ^ (-β) *
        Real.exp (-(((σ : ℝ) * x) * (u : ℝ) * (1 - z) /
          (1 + (σ : ℝ) * (v : ℝ) * (1 - z))))) := by
  let s := (σ : ℝ) * (1 - z)
  have hs : 0 ≤ s := mul_nonneg σ.property (sub_nonneg.mpr hz₁)
  let F (m : ℕ) (y : ℝ) := affineGammaDensity β u v x y * poissonMass ((σ : ℝ) * y) m * z ^ m
  let G (y : ℝ) := affineGammaDensity β u v x y * Real.exp (-(s * y))
  have hF (m : ℕ) : IntegrableOn (F m) (Ioi 0) :=
    (integrableOn_affineGammaDensity_poissonMass hβ u hv hx σ m).mul_const _
  have hPoint (y : ℝ) : HasSum (fun m => F m y) (G y) := by
    have he := (hasSum_poissonMass_mul_pow ((σ : ℝ) * y) z).mul_left
      (affineGammaDensity β u v x y)
    convert he using 1
    · funext m
      unfold F
      ring
    · dsimp only [G, s]
      congr 2
      ring
  have hNorm : ∀ m, ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ‖F m y‖ ≤ F m y := by
    intro m
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_of_nonneg]
    exact mul_nonneg (mul_nonneg (affineGammaDensity_nonneg hβ u v hx y)
      (poissonMass_nonneg (mul_nonneg σ.property (le_of_lt (show 0 < y from hy))) m))
      (pow_nonneg hz _)
  have hG : IntegrableOn G (Ioi 0) := by
    refine (integrableOn_affineGammaDensity hβ u hv hx).mono' ?_ ?_
    · exact ((measurable_affineGammaDensity β u v x).mul
        ((measurable_id'.const_mul s).neg.exp)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
      have hq := affineGammaDensity_nonneg hβ u v hx y
      rw [show G y = _ by rfl, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hs (le_of_lt (show 0 < y from hy)))))
  have hG' : Integrable (fun y => ∑' m, F m y) (volume.restrict (Ioi (0 : ℝ))) := by
    simp_rw [(hPoint _).tsum_eq]
    exact hG
  have hSum := hasSum_integral_of_dominated_convergence F
    (fun m => (hF m).aestronglyMeasurable) hNorm
    (ae_of_all _ fun y => (hPoint y).summable) hG' (ae_of_all _ hPoint)
  convert hSum using 1
  · funext m
    simp only [F, integral_mul_const]
  · rw [show (∫ y in Ioi (0 : ℝ), G y) =
      (1 / (1 + s * (v : ℝ))) ^ β * Real.exp (-((u : ℝ) * x * s / (1 + s * (v : ℝ)))) from
      integral_affineGammaDensity_laplace hβ u hv hx hs]
    have hr : 0 < 1 + s * (v : ℝ) := by positivity
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
    dsimp [s]
    congr 2 <;> ring

/-- The scalar Miclo–Patie identity in the continuous-to-discrete direction.
The critical and stationary specializations are (24) and (30). -/
theorem scalar_forward_gateway {β x : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) (hx : 0 ≤ x) (σ : ℝ≥0)
    (hu : (u : ℝ) ≤ 1 + (σ : ℝ) * (v : ℝ)) (m : ℕ) :
    (∫ y in Ioi (0 : ℝ), affineGammaDensity β u v x y * poissonMass ((σ : ℝ) * y) m) =
      ∑' n, poissonMass ((σ : ℝ) * x) n * affineDiscreteMass β u (σ * v) n m := by
  let l (m : ℕ) := ∫ y in Ioi (0 : ℝ),
    affineGammaDensity β u v x y * poissonMass ((σ : ℝ) * y) m
  let r (m : ℕ) := ∑' n, poissonMass ((σ : ℝ) * x) n * affineDiscreteMass β u (σ * v) n m
  have hr := hasSum_poissonMass_affineDiscreteMass hβ
    (mul_nonneg σ.property hx) u (σ * v) (by simpa only [NNReal.coe_mul] using hu)
  have hl : Summable l := by
    simpa only [l, one_pow, mul_one] using
      (hasSum_affineGammaDensity_poissonMass_mul_pow hβ u hv hx σ
        (z := 1) zero_le_one le_rfl).summable
  refine congrFun (eq_of_tsum_mul_pow_eq hl hr.summable ?_) m
  intro z hz
  have hL := (hasSum_affineGammaDensity_poissonMass_mul_pow hβ u hv hx σ hz.1.le hz.2.le).tsum_eq
  have hR := (hasSum_poissonMass_affineDiscreteMass_mul_pow hβ
    (mul_nonneg σ.property hx) u (σ * v) (by simpa only [NNReal.coe_mul] using hu) hz.1.le hz.2.le).tsum_eq
  rw [NNReal.coe_mul] at hR
  have hSign (a b c d : ℝ) : -(a * b * c / d) = -a * b * c / d := by
    ring
  rw [hSign] at hL
  exact hL.trans hR.symm

end LeanGateway
