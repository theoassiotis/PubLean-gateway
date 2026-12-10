module

public import LeanGateway.Statements
public import Mathlib.Probability.Kernel.Composition.CompMap

@[expose] public section

open ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace LeanGateway

@[simp] theorem dilationKernel_one (n : ℕ) : dilationKernel n 1 = Kernel.id := by
  have h : dilate (n := n) 1 = id := by
    funext x
    apply Subtype.ext
    funext i
    change ((1 : ℝ≥0) : ℝ) * x.val i = x.val i
    simp
  unfold dilationKernel Kernel.id
  exact Kernel.deterministic_congr h

theorem dilationKernel_comp (n : ℕ) (w v : ℝ≥0) :
    dilationKernel n w ∘ₖ dilationKernel n v = dilationKernel n (w * v) := by
  rw [dilationKernel, dilationKernel, Kernel.deterministic_comp_deterministic]
  unfold dilationKernel
  refine Kernel.deterministic_congr ?_
  funext x
  apply Subtype.ext
  funext i
  exact (mul_assoc (w : ℝ) (v : ℝ) (x.val i)).symm

/-- The first composition in Remark 1.6, equation (12). The representation of
`nonstationaryC` by the density in (5) is a separate identity. -/
theorem remark16_forward (n : ℕ) (β : ℝ) :
    gammaLink n β ∘ₖ poissonLink n = nonstationaryC n β 1 := by
  simp [nonstationaryC, continuousAffine, poissonLinkScaled]

theorem dilationKernel_comp_continuousAffine (n : ℕ) (β : ℝ) (w u v : ℝ≥0) (hw : 0 < w) :
    dilationKernel n w ∘ₖ continuousAffine n β u v =
      continuousAffine n β (w * u) (w * v) := by
  have h : (w * u) / (w * v) = u / v := mul_div_mul_left _ _ hw.ne'
  simp only [continuousAffine, h, ← Kernel.comp_assoc, dilationKernel_comp]

/-- Critical time (e^t-1) used to obtain the stationary continuous dynamics. -/
noncomputable def stationaryClock (t : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (t : ℝ) - 1, sub_nonneg.mpr (Real.one_le_exp (by exact t.property))⟩

theorem stationaryClock_pos {t : ℝ≥0} (ht : 0 < t) : 0 < stationaryClock t := by
  change (0 : ℝ) < Real.exp (t : ℝ) - 1
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by exact ht))

@[simp] theorem stationaryClock_zero : stationaryClock 0 = 0 := by
  apply NNReal.eq
  change Real.exp 0 - 1 = 0
  simp

theorem decay_pos (t : ℝ≥0) : 0 < decay t := Real.exp_pos _

theorem decay_le_one (t : ℝ≥0) : decay t ≤ 1 := by
  change Real.exp (-(t : ℝ)) ≤ 1
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property)

theorem decay_mul_stationaryClock (t : ℝ≥0) :
    decay t * stationaryClock t = 1 - decay t := by
  apply NNReal.eq
  rw [NNReal.coe_sub (decay_le_one t), NNReal.coe_mul]
  change Real.exp (-(t : ℝ)) * (Real.exp (t : ℝ) - 1) = 1 - Real.exp (-(t : ℝ))
  rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The continuous stationary kernel is the critical kernel at clock
`exp t - 1`, followed by dilation by `exp (-t)`. -/
theorem stationaryC_eq_dilation_nonstationaryC (n : ℕ) (β : ℝ) (t : ℝ≥0) :
    stationaryC n β t =
      dilationKernel n (decay t) ∘ₖ nonstationaryC n β (stationaryClock t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · have h : decay 0 = 1 := by
      apply NNReal.eq
      change Real.exp (-0) = 1
      simp
    simp [stationaryC, nonstationaryC, h]
  · simp only [stationaryC, nonstationaryC, ite_eq_right ht.ne',
      ite_eq_right (stationaryClock_pos ht).ne']
    rw [dilationKernel_comp_continuousAffine _ _ _ _ _ (decay_pos t),
      mul_one, decay_mul_stationaryClock]

end LeanGateway
