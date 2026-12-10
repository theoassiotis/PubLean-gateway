module

public import LeanGateway.ForwardResults
public import LeanGateway.PoissonSeparation
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory ZeroAtInfty

namespace LeanGateway

/-- The affine composition law can also be checked by cancellation through the
Poisson gateway after the determinant lift and the discrete composition law. -/
theorem continuousAffine_comp {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u₁ v₁ u₂ v₂ : ℝ≥0} (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (hu₁' : u₁ ≤ 1) (hu₂' : u₂ ≤ 1) :
    continuousAffine n β u₂ v₂ ∘ₖ continuousAffine n β u₁ v₁ =
      continuousAffine n β (u₂ * u₁) (v₂ + u₂ * v₁) := by
  have hbound {u v : ℝ≥0} (hu : u ≤ 1) : (u : ℝ) ≤ 1 + (v : ℝ) :=
    (show (u : ℝ) ≤ 1 from hu).trans (le_add_of_nonneg_right (NNReal.coe_nonneg v))
  have hle : u₂ * u₁ ≤ 1 := by simpa using mul_le_mul' hu₂' hu₁'
  have hu : 0 < u₂ * u₁ := mul_pos hu₂ hu₁
  have hv : 0 < v₂ + u₂ * v₁ := add_pos_of_pos_of_nonneg hv₂ zero_le
  have hFw {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (h₁ : u ≤ 1) :
      poissonLink n ∘ₖ continuousAffine n β u v = discreteAffine n β u v ∘ₖ poissonLink n := by
    have hV : (u : ℝ) ≤ 1 + (1 : ℝ) * (v : ℝ) := by simpa only [one_mul] using (hbound h₁)
    have hD := discreteAffine_isFellerMarkov (n := n) hβ u v hu (hbound h₁)
    have h := forward_gateway hβ hu hv (σ := 1) (by norm_num) hV
      (by simpa only [one_mul] using hD)
    simpa [poissonLinkScaled] using h
  have h₁ := (continuousAffine_isFellerMarkov n hβ hu₁ hv₁).1
  have h₂ := (continuousAffine_isFellerMarkov n hβ hu₂ hv₂).1
  have h₃ := (continuousAffine_isFellerMarkov n hβ hu hv).1
  let L := continuousAffine n β u₂ v₂ ∘ₖ continuousAffine n β u₁ v₁
  let R := continuousAffine n β (u₂ * u₁) (v₂ + u₂ * v₁)
  have hL : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))
  have hR : IsMarkovKernel R := h₃
  have hEq : poissonLink n ∘ₖ L = poissonLink n ∘ₖ R := by
    dsimp only [L, R]
    rw [← Kernel.comp_assoc, hFw hu₂ hv₂ hu₂', Kernel.comp_assoc, hFw hu₁ hv₁ hu₁',
      ← Kernel.comp_assoc, discreteAffine_comp hβ _ _ _ _ (hbound hu₁') (hbound hu₂'), hFw hu hv hle]
  apply Kernel.ext
  intro x
  apply poissonLink_measure_comp_injective (L x) (R x)
  exact congrArg (fun P : Kernel (CChamber n) (DChamber n) => P x) hEq

@[simp] theorem nonstationaryC_zero (n : ℕ) (β : ℝ) :
    nonstationaryC n β 0 = Kernel.id := by simp [nonstationaryC]

@[simp] theorem stationaryC_zero (n : ℕ) (β : ℝ) :
    stationaryC n β 0 = Kernel.id := by simp [stationaryC]

theorem decay_lt_one {t : ℝ≥0} (ht : 0 < t) : decay t < 1 := by
  change Real.exp (-(t : ℝ)) < 1
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)

theorem nonstationaryC_isFellerMarkov {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    IsFellerMarkov (nonstationaryC n β t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [nonstationaryC_zero]
    exact ⟨inferInstance, fun f => ⟨f, fun x => (integral_dirac (fun y => f y) x).symm⟩⟩
  · simp only [nonstationaryC, ite_eq_right ht.ne']
    exact continuousAffine_isFellerMarkov n hβ (by norm_num) ht

theorem stationaryC_isFellerMarkov {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    IsFellerMarkov (stationaryC n β t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [stationaryC_zero, ← nonstationaryC_zero n β]
    exact nonstationaryC_isFellerMarkov hβ 0
  · simp only [stationaryC, ite_eq_right ht.ne']
    exact continuousAffine_isFellerMarkov n hβ (decay_pos t) (tsub_pos_of_lt (decay_lt_one ht))

theorem nonstationaryC_hasContinuousDetDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) : HasContinuousDetDensity (nonstationaryC n β t) β 1 t := by
  simpa only [nonstationaryC, ite_eq_right ht.ne'] using
    (continuousAffine_hasContinuousDetDensity (n := n) hβ (u := 1) (by norm_num) ht)

theorem stationaryC_hasContinuousDetDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) :
    HasContinuousDetDensity (stationaryC n β t) β (decay t) (1 - decay t) := by
  simpa only [stationaryC, ite_eq_right ht.ne'] using
    (continuousAffine_hasContinuousDetDensity (n := n) hβ
      (decay_pos t) (tsub_pos_of_lt (decay_lt_one ht)))

theorem nonstationaryC_comp {n : ℕ} {β : ℝ} (hβ : 0 < β) (s t : ℝ≥0) :
    nonstationaryC n β (s + t) = nonstationaryC n β t ∘ₖ nonstationaryC n β s := by
  rcases eq_zero_or_pos s with rfl | hs
  · simp
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  have hst : s + t ≠ 0 := by positivity
  simp only [nonstationaryC, ite_eq_right hs.ne', ite_eq_right ht.ne', ite_eq_right hst]
  rw [continuousAffine_comp hβ (by norm_num) hs (by norm_num) ht le_rfl le_rfl]
  simp [add_comm]

theorem stationaryC_comp {n : ℕ} {β : ℝ} (hβ : 0 < β) (s t : ℝ≥0) :
    stationaryC n β (s + t) = stationaryC n β t ∘ₖ stationaryC n β s := by
  rcases eq_zero_or_pos s with rfl | hs
  · simp
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  have hst : s + t ≠ 0 := by positivity
  simp only [stationaryC, ite_eq_right hs.ne', ite_eq_right ht.ne', ite_eq_right hst]
  rw [continuousAffine_comp hβ (decay_pos _) (tsub_pos_of_lt (decay_lt_one hs))
    (decay_pos _) (tsub_pos_of_lt (decay_lt_one ht)) (decay_le_one _) (decay_le_one _), decay_add]
  congr 1
  apply NNReal.eq
  have hProd : decay t * decay s ≤ 1 := by
    rw [← decay_add]
    exact decay_le_one _
  simp only [NNReal.coe_add, NNReal.coe_sub (decay_le_one _),
    NNReal.coe_sub hProd, NNReal.coe_one, NNReal.coe_mul]
  ring

end LeanGateway
