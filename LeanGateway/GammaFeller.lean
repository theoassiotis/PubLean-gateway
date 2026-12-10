module

public import LeanGateway.GammaLink
public import LeanGateway.Statements
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology ZeroAtInfty

namespace LeanGateway

theorem tendsto_discrete_total_cocompact (n : ℕ) :
    Tendsto (fun y : DChamber n => ∑ i, y.val i) (cocompact _) atTop := by
  rw [cocompact_eq_cofinite, tendsto_atTop]
  intro M
  rw [eventually_cofinite]
  have hf : {a : Fin n → ℕ | ∀ i, a i ∈ Iic M}.Finite :=
    Set.Finite.pi' fun _ => finite_Iic M
  refine (hf.preimage Subtype.val_injective.injOn).subset ?_
  intro y hy
  change ¬ M ≤ ∑ i, y.val i at hy
  intro i
  exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => Nat.zero_le (y.val j))
    (Finset.mem_univ i)).trans (lt_of_not_ge hy).le

private theorem gammaLink_traceLaplace_one {n : ℕ} {β : ℝ} (hβ : 0 < β) (y : DChamber n) :
    (∫ x, Real.exp (-∑ i, x.val i) ∂(gammaLink n β y)) =
      ((1 / 2 : ℝ) ^ β) ^ n * (∏ j : Fin n, (1 / 2 : ℝ) ^ (j : ℕ)) *
        (1 / 2 : ℝ) ^ (∑ i, y.val i) := by
  change (∫ x, Real.exp (-∑ i, x.val i) ∂((chamberVolume n).withDensity
    (ENNReal.ofReal ∘ gammaLinkDensity β y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (measurable_gammaLinkDensity β y))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply]
  simp_rw [ENNReal.toReal_ofReal (gammaLinkDensity_nonneg hβ y _), smul_eq_mul]
  have he := (gammaLinkDensity_trace_tilt (s := 1) hβ (by norm_num) y).2
  simp only [one_mul] at he
  rw [he]
  norm_num only [one_add_one_eq_two]
  simp_rw [Real.rpow_add (by norm_num : 0 < (1 / 2 : ℝ)), Real.rpow_natCast,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- The gamma trace transform forces escape from every compact chamber set
when the ordered sites tend to infinity. -/
theorem gammaLink_compact_escape {n : ℕ} {β : ℝ} (hβ : 0 < β) {C : Set (CChamber n)}
    (hC : IsCompact C) :
    Tendsto (fun y => (gammaLink n β y).real C) (cocompact _) (𝓝 0) := by
  let _ := gammaLink_isMarkovKernel n hβ
  let trace (x : CChamber n) : ℝ := ∑ i, x.val i
  have hTrace : Continuous trace :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val
  obtain ⟨R, hR⟩ := (hC.image hTrace).bddAbove
  let c : ℝ := Real.exp R * ((1 / 2 : ℝ) ^ β) ^ n *
    (∏ j : Fin n, (1 / 2 : ℝ) ^ (j : ℕ))
  have hbound (y : DChamber n) : (gammaLink n β y).real C ≤
      c * (1 / 2 : ℝ) ^ (∑ i, y.val i) := by
    let ν := gammaLink n β y
    have hInt : Integrable (fun x => Real.exp (-trace x)) ν := by
      refine (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.comp hTrace.neg).aestronglyMeasurable ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (Finset.sum_nonneg fun i _ => x.property.2 i))
    calc
      ν.real C = ∫ x, C.indicator (fun _ : CChamber n => (1 : ℝ)) x ∂ν := by
        rw [integral_indicator hC.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ x, Real.exp R * Real.exp (-trace x) ∂ν := by
        apply integral_mono ((integrable_const _).indicator hC.isClosed.measurableSet)
          (hInt.const_mul _)
        intro x
        by_cases hx : x ∈ C
        · rw [Set.indicator_of_mem hx]
          change 1 ≤ Real.exp R * Real.exp (-trace x)
          rw [← Real.exp_add, ← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          exact sub_nonneg.mpr (hR (mem_image_of_mem trace hx))
        · rw [Set.indicator_of_notMem hx]
          positivity
      _ = _ := by
        rw [integral_const_mul]
        change Real.exp R * (∫ x, Real.exp (-∑ i, x.val i) ∂(gammaLink n β y)) = _
        rw [gammaLink_traceLaplace_one hβ]
        simp only [c, mul_assoc]
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_discrete_total_cocompact n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hpow.const_mul c)
  · exact fun _ => ENNReal.toReal_nonneg
  · exact hbound

 


theorem isFellerMarkov_of_compact_escape {S T : Type*}
    [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace T] [T2Space T]
    [MeasurableSpace S] [MeasurableSpace T] [BorelSpace T]
    (K : Kernel S T) [IsMarkovKernel K]
    (hEscape : ∀ C : Set T, IsCompact C →
      Tendsto (fun x => (K x).real C) (cocompact S) (𝓝 0)) :
    IsFellerMarkov K := by
  refine ⟨inferInstance, fun f => ⟨⟨⟨fun x => ∫ y, f y ∂K x, ?_⟩, ?_⟩, fun _ => rfl⟩⟩
  · exact continuous_of_discreteTopology
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hf : ∀ᶠ y in cocompact T, ‖f y‖ < ε / 2 := by
      simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε))
    obtain ⟨C, hC, hsmall⟩ := mem_cocompact.mp hf
    have hδ := (hEscape C hC).const_mul ‖f.toBCF‖
    rw [mul_zero] at hδ
    filter_upwards [hδ.eventually_lt_const (half_pos hε)] with x hx
    let H := C.indicator (fun _ : T => ‖f.toBCF‖)
    have hH : Integrable H (K x) := (integrable_const _).indicator hC.isClosed.measurableSet
    have hb : (∫ y, ‖f y‖ ∂K x) ≤ ∫ y, H y + ε / 2 ∂K x := by
      apply integral_mono (f.toBCF.integrable (μ := K x)).norm (hH.add (integrable_const _))
      intro y
      change ‖f y‖ ≤ H y + ε / 2
      by_cases hy : y ∈ C
      · rw [show H y = ‖f.toBCF‖ from indicator_of_mem hy _]
        exact (f.toBCF.norm_coe_le_norm y).trans (le_add_of_nonneg_right (half_pos hε).le)
      · rw [show H y = 0 from indicator_of_notMem hy _, zero_add]
        exact (hsmall hy).le
    change dist (∫ y, f y ∂K x) 0 < ε
    rw [dist_zero_right]
    apply ((norm_integral_le_integral_norm _).trans hb).trans_lt
    rw [integral_add hH (integrable_const _), integral_const, probReal_univ, one_smul,
      show (∫ y, H y ∂K x) = (K x).real C * ‖f.toBCF‖ by
        dsimp only [H]
        rw [integral_indicator hC.isClosed.measurableSet, setIntegral_const, smul_eq_mul]]
    linarith

theorem gammaLink_isFellerMarkov (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsFellerMarkov (gammaLink n β) := by
  have := gammaLink_isMarkovKernel n hβ
  exact isFellerMarkov_of_compact_escape _ (fun _ hC => gammaLink_compact_escape hβ hC)

end LeanGateway
