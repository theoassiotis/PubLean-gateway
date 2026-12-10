import LeanGateway.DiscreteFeller
import LeanGateway.DiscreteFellerBridge

namespace LeanGateway

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology ZeroAtInfty
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Concentration on the starting singleton controls every bounded continuous test. -/
theorem norm_integral_sub_le_singleton_compl {n : ℕ}
    (μ : Measure (DChamber n)) [IsProbabilityMeasure μ] (f : C₀(DChamber n, ℝ))
    (x : DChamber n) :
    ‖(∫ y, f y ∂μ) - f x‖ ≤ (2 * ‖f.toBCF‖) * (1 - μ.real {x}) := by
  let H := ({x}ᶜ : Set (DChamber n)).indicator (fun _ => 2 * ‖f.toBCF‖)
  have hf : Integrable (f : DChamber n → ℝ) μ := f.toBCF.integrable (μ := μ)
  have hi : Integrable (fun y => f y - f x) μ := hf.sub (integrable_const _)
  have hH : Integrable H μ := (integrable_const _).indicator (measurableSet_singleton x).compl
  have he : (∫ y, f y ∂μ) - f x = ∫ y, f y - f x ∂μ := by
    rw [integral_sub hf (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
  rw [he]
  calc
    _ ≤ ∫ y, ‖f y - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, H y ∂μ := by
      apply integral_mono hi.norm hH
      intro y
      by_cases hy : y = x
      · subst y; simp [H]
      · rw [show H y = 2 * ‖f.toBCF‖ from Set.indicator_of_mem (by simpa using hy) _]
        have hy' : ‖f y‖ ≤ ‖f.toBCF‖ := f.toBCF.norm_coe_le_norm y
        have hx' : ‖f x‖ ≤ ‖f.toBCF‖ := f.toBCF.norm_coe_le_norm x
        exact (norm_sub_le _ _).trans (by linarith)
    _ = _ := by
      dsimp only [H]
      rw [integral_indicator (measurableSet_singleton x).compl, setIntegral_const,
        smul_eq_mul, probReal_compl_eq_one_sub (measurableSet_singleton x)]
      ring

theorem tendsto_integral_of_singleton_concentration {n : ℕ}
    (P : ℝ≥0 → Kernel (DChamber n) (DChamber n))
    (hmarkov : ∀ t, IsMarkovKernel (P t)) (x : DChamber n)
    (hdiag : Tendsto (fun t => (P t x).real {x}) (𝓝 0) (𝓝 1))
    (f : C₀(DChamber n, ℝ)) :
    Tendsto (fun t => ∫ y, f y ∂P t x) (𝓝 0) (𝓝 (f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiag).const_mul (2 * ‖f.toBCF‖)
  simp only [sub_self, mul_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht
  let := hmarkov t
  exact norm_integral_sub_le_singleton_compl (P t x) f x

theorem isFellerMarkov_id_discrete (n : ℕ) :
    IsFellerMarkov (Kernel.id : Kernel (DChamber n) (DChamber n)) := by
  refine ⟨inferInstance, fun f => ⟨f, ?_⟩⟩
  intro x
  simp [Kernel.id_apply]

theorem nonstationaryD_isFellerMarkov {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    IsFellerMarkov (nonstationaryD n β t) := by
  by_cases ht : t = 0
  · subst t; rw [nonstationaryD_zero]; exact isFellerMarkov_id_discrete n
  · simp only [nonstationaryD, ite_eq_right ht]
    exact discreteAffine_isFellerMarkov hβ 1 t (by norm_num) (by simp)

theorem nonstationaryD_singleton_self_tendsto {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x : DChamber n) :
    Tendsto (fun t => (nonstationaryD n β t x).real {x}) (𝓝 0) (𝓝 1) := by
  have he (t : ℝ≥0) : (nonstationaryD n β t x).real {x} = discreteAffineDensity β 1 t x x := by
    by_cases ht : t = 0
    · subst t
      simp [nonstationaryD_zero, Kernel.id_apply, measureReal_def,
        discreteAffineDensity_identity_self hβ x]
    · rw [nonstationaryD, ite_eq_right ht, measureReal_def, discreteAffine_singleton,
        ENNReal.toReal_ofReal (discreteAffineDensity_nonneg hβ 1 t (by simp) x x)]
  simp_rw [he]
  have hp : Tendsto (fun t : ℝ≥0 => ((1 : ℝ≥0), t)) (𝓝 0) (𝓝 (1, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  simpa only [Function.comp_def, discreteAffineDensity_identity_self hβ x] using
    (continuousAt_discreteAffineDensity_identity hβ x x).tendsto.comp hp

theorem nonstationaryD_isFellerMarkovSemigroup {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    IsFellerMarkovSemigroup (nonstationaryD n β) := by
  apply discreteFellerSemigroup_of_pointwise _ (nonstationaryD_zero n β)
    (nonstationaryD_comp hβ) (nonstationaryD_isFellerMarkov hβ)
  intro f x
  exact tendsto_integral_of_singleton_concentration _ (nonstationaryD_isMarkovKernel hβ) x
    (nonstationaryD_singleton_self_tendsto hβ x) f

@[simp] theorem decay_zero : decay 0 = 1 := by
  apply NNReal.eq
  change Real.exp (-(0 : ℝ)) = 1
  simp

theorem continuous_decay : Continuous decay := by
  unfold decay
  exact Continuous.subtype_mk (by fun_prop) _

theorem stationaryD_isFellerMarkov {n : ℕ} {β : ℝ} (hβ : 0 < β) (σ t : ℝ≥0) :
    IsFellerMarkov (stationaryD n β σ t) := by
  by_cases ht : t = 0
  · subst t; rw [stationaryD_zero]; exact isFellerMarkov_id_discrete n
  · simp only [stationaryD, ite_eq_right ht]
    apply discreteAffine_isFellerMarkov hβ _ _ (decay_pos t)
    have h := decay_le_one t
    have hd : (0 : ℝ) ≤ (σ * (1 - decay t) : ℝ≥0) := NNReal.coe_nonneg _
    exact (show (decay t : ℝ) ≤ 1 from h).trans (by linarith)

theorem stationaryD_singleton_self_tendsto {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (σ : ℝ≥0) (x : DChamber n) :
    Tendsto (fun t => (stationaryD n β σ t x).real {x}) (𝓝 0) (𝓝 1) := by
  have hbound (t : ℝ≥0) : (decay t : ℝ) ≤ 1 + (σ * (1 - decay t) : ℝ≥0) := by
    have h := decay_le_one t
    have hd : (0 : ℝ) ≤ (σ * (1 - decay t) : ℝ≥0) := NNReal.coe_nonneg _
    exact (show (decay t : ℝ) ≤ 1 from h).trans (by linarith)
  have he (t : ℝ≥0) : (stationaryD n β σ t x).real {x} =
      discreteAffineDensity β (decay t) (σ * (1 - decay t)) x x := by
    by_cases ht : t = 0
    · subst t
      simp [stationaryD_zero, Kernel.id_apply, measureReal_def,
        discreteAffineDensity_identity_self hβ x]
    · rw [stationaryD, ite_eq_right ht, measureReal_def, discreteAffine_singleton,
        ENNReal.toReal_ofReal (discreteAffineDensity_nonneg hβ _ _ (hbound t) x x)]
  simp_rw [he]
  have hp : Tendsto (fun t : ℝ≥0 => (decay t, σ * (1 - decay t))) (𝓝 0) (𝓝 (1, 0)) := by
    have hc : Continuous (fun t : ℝ≥0 => (decay t, σ * (1 - decay t))) :=
      continuous_decay.prodMk (continuous_const.mul (continuous_const.sub continuous_decay))
    simpa only [decay_zero, tsub_self, mul_zero] using hc.tendsto 0
  simpa only [Function.comp_def, discreteAffineDensity_identity_self hβ x] using
    (continuousAt_discreteAffineDensity_identity hβ x x).tendsto.comp hp

theorem stationaryD_isFellerMarkovSemigroup {n : ℕ} {β : ℝ} (hβ : 0 < β) (σ : ℝ≥0) :
    IsFellerMarkovSemigroup (stationaryD n β σ) := by
  apply discreteFellerSemigroup_of_pointwise _ (stationaryD_zero n β σ)
    (stationaryD_comp hβ σ) (stationaryD_isFellerMarkov hβ σ)
  intro f x
  exact tendsto_integral_of_singleton_concentration _ (stationaryD_isMarkovKernel hβ σ) x
    (stationaryD_singleton_self_tendsto hβ σ x) f

end
end LeanGateway
