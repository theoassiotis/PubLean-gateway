module

public import LeanGateway.Kernels
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace LeanGateway

theorem poissonMass_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ poissonMass x k := by
  unfold poissonMass
  positivity

/-- The probability-generating function of the scalar Poisson link. -/
theorem hasSum_poissonMass_mul_pow (x z : ℝ) :
    HasSum (fun k : ℕ => poissonMass x k * z ^ k) (Real.exp (x * (z - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (x * z)).mul_left (Real.exp (-x))
  simp only [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  · funext k
    rw [poissonMass, mul_pow]
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

theorem hasSum_poissonMass (x : ℝ) : HasSum (poissonMass x) 1 := by
  simpa using hasSum_poissonMass_mul_pow x 1

/-- The Poisson expectation of the falling factorial of order `k` is `x^k`. -/
theorem hasSum_poissonMass_descFactorial (x : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ => poissonMass x m * (m.descFactorial k : ℝ)) (x ^ k) := by
  let f (m : ℕ) := poissonMass x m * (m.descFactorial k : ℝ)
  have h0 : (∑ m ∈ Finset.range k, f m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hm)]
  apply (hasSum_nat_add_iff' (f := f) (g := x ^ k) k).mp
  rw [h0, sub_zero]
  convert (hasSum_poissonMass x).mul_left (x ^ k) using 1
  · funext m
    have hle : k ≤ m + k := by omega
    have hfac : (((m + k).factorial : ℕ) : ℝ) =
        (m.factorial : ℝ) * (((m + k).descFactorial k : ℕ) : ℝ) := by
      exact_mod_cast ((Nat.factorial_mul_descFactorial hle).symm.trans (by
        rw [Nat.add_sub_cancel]))
    have hne : (((m + k).descFactorial k : ℕ) : ℝ) ≠ 0 := by
      have hd : (m + k).descFactorial k ≠ 0 :=
        fun hz => (not_lt_of_ge hle) (Nat.descFactorial_eq_zero_iff_lt.mp hz)
      exact_mod_cast hd
    simp only [f, poissonMass, pow_add, hfac]
    field_simp [hne]
  · simp

theorem measurable_gammaDensity (a : ℝ) : Measurable (gammaDensity a) := by
  exact Measurable.ite measurableSet_Ioi
    (((measurable_id'.pow_const (a - 1)).mul measurable_id'.neg.exp).div_const _)
    measurable_const

theorem gammaDensity_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ gammaDensity a x := by
  unfold gammaDensity
  split_ifs <;> positivity

private theorem gammaDensity_rpow_exp_eq (a q s : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaDensity a x * x ^ q * Real.exp (-(s * x)) =
      (x ^ (a + q - 1) * Real.exp (-((1 + s) * x))) / Real.Gamma a := by
  rw [gammaDensity, ite_eq_left hx]
  calc
    _ = (x ^ (a - 1) * x ^ q) *
        (Real.exp (-x) * Real.exp (-(s * x))) / Real.Gamma a := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.exp_add,
        show a - 1 + q = a + q - 1 by ring,
        show -x + -(s * x) = -((1 + s) * x) by ring]

theorem integrableOn_gammaDensity_rpow_exp {a q s : ℝ} (haq : 0 < a + q)
    (hs : 0 < 1 + s) :
    IntegrableOn (fun x : ℝ => gammaDensity a x * x ^ q * Real.exp (-(s * x))) (Ioi 0) := by
  have hScaled : IntegrableOn
      (fun x : ℝ => Real.exp (-((1 + s) * x)) * ((1 + s) * x) ^ (a + q - 1)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun x => Real.exp (-x) * x ^ (a + q - 1)) 0 hs).mpr
    simpa only [mul_zero] using Real.GammaIntegral_convergent haq
  have h := (hScaled.div_const ((1 + s) ^ (a + q - 1))).div_const (Real.Gamma a)
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h
  intro x hx
  have hx' : 0 < x := hx
  change (Real.exp (-((1 + s) * x)) * ((1 + s) * x) ^ (a + q - 1) /
      (1 + s) ^ (a + q - 1)) / Real.Gamma a =
      gammaDensity a x * x ^ q * Real.exp (-(s * x))
  rw [gammaDensity_rpow_exp_eq a q s hx', Real.mul_rpow hs.le hx'.le]
  have hz := (Real.rpow_pos_of_pos hs (a + q - 1)).ne'
  rw [mul_left_comm, mul_div_cancel_left₀ _ hz]
  congr 1
  exact mul_comm _ _

/-- Scalar gamma moments and exponential tilts from Euler's integral. -/
theorem integral_gammaDensity_rpow_exp {a q s : ℝ} (haq : 0 < a + q) (hs : 0 < 1 + s) :
    (∫ x in Ioi (0 : ℝ), gammaDensity a x * x ^ q * Real.exp (-(s * x))) =
      (1 / (1 + s)) ^ (a + q) * Real.Gamma (a + q) / Real.Gamma a := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), (x ^ (a + q - 1) * Real.exp (-((1 + s) * x))) /
        Real.Gamma a := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun _ hx => gammaDensity_rpow_exp_eq a q s hx
    _ = _ := by
      rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi haq hs]

theorem integral_gammaDensity_pow_exp {a s : ℝ} (ha : 0 < a) (hs : 0 < 1 + s) (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), gammaDensity a x * x ^ m * Real.exp (-(s * x))) =
      (1 / (1 + s)) ^ (a + (m : ℝ)) * Real.Gamma (a + (m : ℝ)) / Real.Gamma a := by
  simpa only [Real.rpow_natCast] using
    (integral_gammaDensity_rpow_exp (a := a) (q := (m : ℝ)) (by positivity) hs)

/-- Laplace transform of the unit-scale gamma link. -/
theorem integral_gammaDensity_laplace {a s : ℝ} (ha : 0 < a) (hs : 0 < 1 + s) :
    (∫ x in Ioi (0 : ℝ), gammaDensity a x * Real.exp (-(s * x))) =
      (1 / (1 + s)) ^ a := by
  simpa [(Real.Gamma_pos_of_pos ha).ne'] using
    integral_gammaDensity_pow_exp ha hs 0

theorem gamma_ratio_eq_eval_ascPochhammer {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + (m : ℝ)) / Real.Gamma a = (ascPochhammer ℝ m).eval a := by
  induction m with
  | zero => simp [ascPochhammer_zero, (Real.Gamma_pos_of_pos ha).ne']
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity),
      ascPochhammer_succ_eval, ← ih]
    ring

/-- Gamma moments are evaluations of the rising factorial polynomial. -/
theorem integral_gammaDensity_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), gammaDensity a x * x ^ m) = (ascPochhammer ℝ m).eval a := by
  simpa [gamma_ratio_eq_eval_ascPochhammer ha] using
    integral_gammaDensity_pow_exp (s := 0) ha (by norm_num) m

theorem integrableOn_gammaDensity_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun x : ℝ => gammaDensity a x * x ^ m) (Ioi 0) := by
  simpa only [Real.rpow_natCast, zero_mul, neg_zero, Real.exp_zero, mul_one] using
    (integrableOn_gammaDensity_rpow_exp (a := a) (q := (m : ℝ)) (s := 0)
      (by positivity) (by norm_num))

private theorem gammaDensity_poissonMass_eq (a d : ℝ) (m : ℕ) (x : ℝ) :
    gammaDensity a x * poissonMass (d * x) m =
      (gammaDensity a x * x ^ m * Real.exp (-(d * x))) *
        (d ^ m / (m.factorial : ℝ)) := by
  rw [poissonMass, mul_pow]
  ring

theorem integrableOn_gammaDensity_poissonMass {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (m : ℕ) :
    IntegrableOn (fun x => gammaDensity a x * poissonMass (d * x) m) (Ioi 0) := by
  simp_rw [gammaDensity_poissonMass_eq]
  change Integrable _ (volume.restrict (Ioi 0))
  have hi := integrableOn_gammaDensity_rpow_exp (a := a) (q := (m : ℝ)) (s := d)
    (by positivity) (by positivity)
  simpa only [Real.rpow_natCast] using hi.mul_const (d ^ m / (m.factorial : ℝ))

/-- Mixing the scalar Poisson link against gamma gives the negative binomial law. -/
theorem integral_gammaDensity_poissonMass {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), gammaDensity a x * poissonMass (d * x) m) =
      negativeBinomialMass a d m := by
  calc
    _ = (∫ x in Ioi (0 : ℝ), gammaDensity a x * x ^ m * Real.exp (-(d * x))) *
        (d ^ m / (m.factorial : ℝ)) := by
      rw [← integral_mul_const]
      simp_rw [gammaDensity_poissonMass_eq]
    _ = _ := by
      rw [integral_gammaDensity_pow_exp ha (by positivity), negativeBinomialMass, one_div,
        Real.inv_rpow (show 0 ≤ 1 + d by positivity)]
      ring

end LeanGateway
