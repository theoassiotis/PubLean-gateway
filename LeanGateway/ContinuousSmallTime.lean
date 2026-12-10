import LeanGateway.PoissonSeparation
import LeanGateway.ContinuousSemigroup
import LeanGateway.DiscreteStrongFeller
import ISDE.Intertwiners.C0Dual
import ISDE.Intertwiners.FellerNormContinuity

namespace LeanGateway

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology ZeroAtInfty
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The Hahn–Banach closure criterion used for the Poisson observation columns. -/
private theorem dense_submodule_of_trivial_annihilator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Submodule ℝ V)
    (hD : ∀ F : V →L[ℝ] ℝ, (∀ f ∈ D, F f = 0) → F = 0) : Dense (D : Set V) := by
  let Q := D.topologicalClosure
  by_contra h
  obtain ⟨f, hf⟩ : ∃ f, f ∉ (Q : Set V) := by
    change ¬ ∀ f, f ∈ closure (D : Set V) at h
    exact not_forall.mp h
  let : IsClosed (Q : Set V) := D.isClosed_topologicalClosure
  have hne : ‖Q.mkQL f‖ ≠ 0 := by
    intro hzero
    exact hf (QuotientAddGroup.norm_mk_eq_zero.mp hzero)
  obtain ⟨F, _, hF⟩ := exists_dual_vector ℝ (Q.mkQL f) hne
  have hz : F.comp Q.mkQL = 0 := by
    apply hD
    intro u hu
    have hQu : u ∈ Q := D.le_topologicalClosure hu
    change F (Q.mkQL u) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (p := Q)).mpr hQu, map_zero]
  exact hne (hF.symm.trans (congrArg (fun G : V →L[ℝ] ℝ => G f) hz))


/-- Poisson observation columns span a dense subspace of the full continuous-chamber C₀ space. -/
theorem dense_span_poissonLinkColumn (n : ℕ) :
    Dense (Submodule.span ℝ (Set.range (@poissonLinkColumn n)) : Set C₀(CChamber n, ℝ)) := by
  let := (isClosed_closedChamber n).isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace
  let := (isClosed_closedChamber n).isClosedEmbedding_subtypeVal.sigmaCompactSpace
  apply dense_submodule_of_trivial_annihilator
  intro F hF
  obtain ⟨μ, ν, hμ, hν, _, _, hrep⟩ := ISDE.exists_finite_regular_integral_sub F
  let := hμ
  let := hν
  have hmass (y : DChamber n) : (∫ x, poissonLinkMass x y ∂μ) = ∫ x, poissonLinkMass x y ∂ν := by
    apply sub_eq_zero.mp
    change (∫ x, (poissonLinkColumn y) x ∂μ) - (∫ x, (poissonLinkColumn y) x ∂ν) = 0
    rw [← hrep (poissonLinkColumn y)]
    exact hF _ (Submodule.subset_span ⟨y, rfl⟩)
  have heq := measure_eq_of_poissonLinkMass_integrals_eq μ ν hmass
  apply ContinuousLinearMap.ext
  intro f
  rw [hrep f, heq, sub_self]
  rfl

/-- The critical continuous kernel acts as a contraction on C₀. -/
def criticalC0Operator (n : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    C₀(CChamber n, ℝ) →L[ℝ] C₀(CChamber n, ℝ) := by
  let := (nonstationaryC_isFellerMarkov (n := n) hβ t).1
  exact ISDE.c0Kernel (nonstationaryC n β t) (nonstationaryC_isFellerMarkov hβ t).2

@[simp] theorem criticalC0Operator_apply {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0)
    (f : C₀(CChamber n, ℝ)) (x : CChamber n) :
    criticalC0Operator n hβ t f x = ∫ y, f y ∂nonstationaryC n β t x := by
  let := (nonstationaryC_isFellerMarkov (n := n) hβ t).1
  exact ISDE.c0Kernel_apply _ _ f x

theorem norm_criticalC0Operator_le {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0)
    (f : C₀(CChamber n, ℝ)) : ‖criticalC0Operator n hβ t f‖ ≤ ‖f‖ := by
  let := (nonstationaryC_isFellerMarkov (n := n) hβ t).1
  exact ISDE.norm_c0Kernel_le _ _ f

/-- The checked forward gateway intertwines the actual C₀ actions. -/
theorem criticalC0Operator_poissonLinkAction {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (t : ℝ≥0) (f : C₀(DChamber n, ℝ)) (x : CChamber n) :
    criticalC0Operator n hβ t (poissonLinkAction f) x =
      ∫ z, (∫ y, f y ∂nonstationaryD n β t z) ∂poissonLink n x := by
  let := (nonstationaryC_isFellerMarkov (n := n) hβ t).1
  let := nonstationaryD_isMarkovKernel (n := n) hβ t
  rw [criticalC0Operator_apply]
  have hleft : (∫ y, f y ∂(poissonLink n ∘ₖ nonstationaryC n β t) x) =
      ∫ z, (∫ y, f y ∂poissonLink n z) ∂nonstationaryC n β t x :=
    Kernel.integral_comp (f.toBCF.integrable (μ := (poissonLink n ∘ₖ nonstationaryC n β t) x))
  simp_rw [← poissonLinkAction_apply f] at hleft
  rw [← hleft, nonstationary_forward_gateway n hβ t]
  exact Kernel.integral_comp (f.toBCF.integrable
    (μ := (nonstationaryD n β t ∘ₖ poissonLink n) x))

/-- Strong continuity first holds on every forward-link image. -/
theorem tendsto_criticalC0Operator_poissonLinkAction {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(DChamber n, ℝ)) :
    Tendsto (fun t => criticalC0Operator n hβ t (poissonLinkAction f)) (𝓝 0)
      (𝓝 (poissonLinkAction f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hstrong := (nonstationaryD_isFellerMarkovSemigroup (n := n) hβ).2.2.2 f (ε / 2) (half_pos hε)
  filter_upwards [hstrong] with t ht
  rw [dist_zero_right, norm_norm]
  apply lt_of_le_of_lt (show ‖criticalC0Operator n hβ t (poissonLinkAction f) - poissonLinkAction f‖ ≤ ε / 2 from ?_)
    (by linarith)
  change ‖(criticalC0Operator n hβ t (poissonLinkAction f) - poissonLinkAction f).toBCF‖ ≤ ε / 2
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖criticalC0Operator n hβ t (poissonLinkAction f) x - poissonLinkAction f x‖ ≤ ε / 2
  rw [criticalC0Operator_poissonLinkAction hβ t f x, poissonLinkAction_apply f x]
  obtain ⟨g, hg⟩ := (nonstationaryD_isFellerMarkov (n := n) hβ t).2 f
  have hi : Integrable (fun z => ∫ y, f y ∂nonstationaryD n β t z) (poissonLink n x) := by
    convert g.toBCF.integrable (μ := poissonLink n x) using 1
    funext z
    exact (hg z).symm
  have hif : Integrable (fun z => f z) (poissonLink n x) := f.toBCF.integrable (μ := poissonLink n x)
  rw [← integral_sub hi hif]
  simpa using norm_integral_le_of_norm_le_const (μ := poissonLink n x)
    (ae_of_all _ fun z => (ht z).le)

/-- The finite target indicator is a C₀ test on the discrete chamber. -/
def discreteSingletonTest {n : ℕ} (z : DChamber n) : C₀(DChamber n, ℝ) where
  toFun y := ({z} : Set (DChamber n)).indicator (fun _ => 1) y
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(isCompact_singleton : IsCompact ({z} : Set (DChamber n))).compl_mem_cocompact] with y hy
    exact (Set.indicator_of_notMem hy _).symm

@[simp] theorem poissonLinkAction_discreteSingletonTest {n : ℕ} (z : DChamber n) :
    poissonLinkAction (discreteSingletonTest z) = poissonLinkColumn z := by
  ext x
  rw [poissonLinkAction_apply]
  change (∫ y, ({z} : Set (DChamber n)).indicator (fun _ => (1 : ℝ)) y ∂poissonLink n x) = poissonLinkMass x z
  rw [integral_indicator (measurableSet_singleton z), setIntegral_const, smul_eq_mul, mul_one,
    poissonLink_real_singleton]

/-- Dense Poisson observations form a convergence core for any contraction family. -/
private theorem tendsto_contractions_of_poissonLinkAction {n : ℕ}
    (T : ℝ≥0 → C₀(CChamber n, ℝ) →L[ℝ] C₀(CChamber n, ℝ))
    (hnorm : ∀ t f, ‖T t f‖ ≤ ‖f‖)
    (himage : ∀ f : C₀(DChamber n, ℝ),
      Tendsto (fun t => T t (poissonLinkAction f)) (𝓝 0) (𝓝 (poissonLinkAction f)))
    (f : C₀(CChamber n, ℝ)) : Tendsto (fun t => T t f) (𝓝 0) (𝓝 f) := by
  have hspan (g : C₀(CChamber n, ℝ))
      (hg : g ∈ Submodule.span ℝ (Set.range (@poissonLinkColumn n))) :
      Tendsto (fun t => T t g) (𝓝 0) (𝓝 g) := by
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨z, rfl⟩ := hf
      simpa only [poissonLinkAction_discreteSingletonTest] using
        himage (discreteSingletonTest z)
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : C₀(CChamber n, ℝ))))
    | add f g hf hg ihf ihg => simpa only [map_add] using ihf.add ihg
    | smul c f hf ih => simpa only [map_smul] using ih.const_smul c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp (dense_span_poissonLinkColumn n f)
    (ε / 3) (by positivity)
  have hdiff : ‖f - g‖ < ε / 3 := by simpa only [dist_eq_norm] using hdist
  have ht := Metric.tendsto_nhds.mp (hspan g hg)
    (ε / 3) (by positivity)
  filter_upwards [ht] with t ht
  rw [dist_eq_norm] at ht ⊢
  have heq : T t f - f =
      T t (f - g) + (T t g - g) + (g - f) := by
    rw [map_sub]
    abel
  rw [heq]
  calc
    _ ≤ (‖T t (f - g)‖ + ‖T t g - g‖) + ‖g - f‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖f - g‖ + ‖T t g - g‖) + ‖g - f‖ := by
      gcongr
      exact hnorm t (f - g)
    _ < ε := by rw [norm_sub_rev g f]; linarith

/-- The exact critical continuous kernels are norm-strongly continuous at zero on all C₀ tests. -/
theorem tendsto_criticalC0Operator_atZero {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(CChamber n, ℝ)) :
    Tendsto (fun t => criticalC0Operator n hβ t f) (𝓝 0) (𝓝 f) :=
  tendsto_contractions_of_poissonLinkAction (criticalC0Operator n hβ)
    (norm_criticalC0Operator_le hβ) (tendsto_criticalC0Operator_poissonLinkAction hβ) f

 
theorem nonstationaryC_strong_atZero {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(CChamber n, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ≥0), ∀ x : CChamber n,
      ‖(∫ y, f y ∂nonstationaryC n β t x) - f x‖ < ε := by
  have ht := Metric.tendsto_nhds.mp (tendsto_criticalC0Operator_atZero hβ f) ε hε
  filter_upwards [ht] with t ht
  intro x
  rw [dist_eq_norm] at ht
  have hb := (criticalC0Operator n hβ t f - f).toBCF.norm_coe_le_norm x
  change ‖criticalC0Operator n hβ t f x - f x‖ ≤ ‖criticalC0Operator n hβ t f - f‖ at hb
  simpa only [criticalC0Operator_apply] using hb.trans_lt ht

/-- In particular, every fixed starting state has the required small-time limit. -/
theorem nonstationaryC_pointwise_atZero {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(CChamber n, ℝ)) (x : CChamber n) :
    Tendsto (fun t => ∫ y, f y ∂nonstationaryC n β t x) (𝓝 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [nonstationaryC_strong_atZero hβ f ε hε] with t ht
  simpa only [dist_eq_norm] using ht x

/-- Unit-scale stationary gateway, including the zero time and dimension endpoints. -/
theorem stationary_forward_gateway_one (n : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    poissonLink n ∘ₖ stationaryC n β t = stationaryD n β 1 t ∘ₖ poissonLink n := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp [stationaryC, stationaryD]
  · have hv : 0 < 1 - decay t := tsub_pos_of_lt (decay_lt_one ht)
    have hV : (decay t : ℝ) ≤ 1 + (1 : ℝ) * ((1 - decay t : ℝ≥0) : ℝ) :=
      (show (decay t : ℝ) ≤ 1 from decay_le_one t).trans
        (le_add_of_nonneg_right (by positivity))
    have hF := stationaryD_isFellerMarkov (n := n) hβ 1 t
    have h := forward_gateway hβ (decay_pos t) hv (σ := 1) (by norm_num) hV
      (by simpa only [stationaryD, ite_eq_right ht.ne', one_mul] using hF)
    simpa [stationaryC, stationaryD, ht.ne', poissonLinkScaled] using h

/-- The stationary continuous kernel acts as a contraction on C₀. -/
def stationaryC0Operator (n : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    C₀(CChamber n, ℝ) →L[ℝ] C₀(CChamber n, ℝ) := by
  let := (stationaryC_isFellerMarkov (n := n) hβ t).1
  exact ISDE.c0Kernel (stationaryC n β t) (stationaryC_isFellerMarkov hβ t).2

@[simp] theorem stationaryC0Operator_apply {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0)
    (f : C₀(CChamber n, ℝ)) (x : CChamber n) :
    stationaryC0Operator n hβ t f x = ∫ y, f y ∂stationaryC n β t x := by
  let := (stationaryC_isFellerMarkov (n := n) hβ t).1
  exact ISDE.c0Kernel_apply _ _ f x

theorem norm_stationaryC0Operator_le {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0)
    (f : C₀(CChamber n, ℝ)) : ‖stationaryC0Operator n hβ t f‖ ≤ ‖f‖ := by
  let := (stationaryC_isFellerMarkov (n := n) hβ t).1
  exact ISDE.norm_c0Kernel_le _ _ f

/-- The checked forward gateway intertwines the actual C₀ actions. -/
theorem stationaryC0Operator_poissonLinkAction {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (t : ℝ≥0) (f : C₀(DChamber n, ℝ)) (x : CChamber n) :
    stationaryC0Operator n hβ t (poissonLinkAction f) x =
      ∫ z, (∫ y, f y ∂stationaryD n β 1 t z) ∂poissonLink n x := by
  let := (stationaryC_isFellerMarkov (n := n) hβ t).1
  let := stationaryD_isMarkovKernel (n := n) hβ 1 t
  rw [stationaryC0Operator_apply]
  have hleft : (∫ y, f y ∂(poissonLink n ∘ₖ stationaryC n β t) x) =
      ∫ z, (∫ y, f y ∂poissonLink n z) ∂stationaryC n β t x :=
    Kernel.integral_comp (f.toBCF.integrable (μ := (poissonLink n ∘ₖ stationaryC n β t) x))
  simp_rw [← poissonLinkAction_apply f] at hleft
  rw [← hleft, stationary_forward_gateway_one n hβ t]
  exact Kernel.integral_comp (f.toBCF.integrable
    (μ := (stationaryD n β 1 t ∘ₖ poissonLink n) x))

/-- Strong continuity first holds on every forward-link image. -/
theorem tendsto_stationaryC0Operator_poissonLinkAction {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(DChamber n, ℝ)) :
    Tendsto (fun t => stationaryC0Operator n hβ t (poissonLinkAction f)) (𝓝 0)
      (𝓝 (poissonLinkAction f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hstrong := (stationaryD_isFellerMarkovSemigroup (n := n) hβ 1).2.2.2 f (ε / 2) (half_pos hε)
  filter_upwards [hstrong] with t ht
  rw [dist_zero_right, norm_norm]
  apply lt_of_le_of_lt (show ‖stationaryC0Operator n hβ t (poissonLinkAction f) - poissonLinkAction f‖ ≤ ε / 2 from ?_)
    (by linarith)
  change ‖(stationaryC0Operator n hβ t (poissonLinkAction f) - poissonLinkAction f).toBCF‖ ≤ ε / 2
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖stationaryC0Operator n hβ t (poissonLinkAction f) x - poissonLinkAction f x‖ ≤ ε / 2
  rw [stationaryC0Operator_poissonLinkAction hβ t f x, poissonLinkAction_apply f x]
  obtain ⟨g, hg⟩ := (stationaryD_isFellerMarkov (n := n) hβ 1 t).2 f
  have hi : Integrable (fun z => ∫ y, f y ∂stationaryD n β 1 t z) (poissonLink n x) := by
    convert g.toBCF.integrable (μ := poissonLink n x) using 1
    funext z
    exact (hg z).symm
  have hif : Integrable (fun z => f z) (poissonLink n x) := f.toBCF.integrable (μ := poissonLink n x)
  rw [← integral_sub hi hif]
  simpa using norm_integral_le_of_norm_le_const (μ := poissonLink n x)
    (ae_of_all _ fun z => (ht z).le)


/-- Norm-strong zero-time continuity for the stationary continuous kernels. -/
theorem tendsto_stationaryC0Operator_atZero {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(CChamber n, ℝ)) :
    Tendsto (fun t => stationaryC0Operator n hβ t f) (𝓝 0) (𝓝 f) :=
  tendsto_contractions_of_poissonLinkAction (stationaryC0Operator n hβ)
    (norm_stationaryC0Operator_le hβ) (tendsto_stationaryC0Operator_poissonLinkAction hβ) f

 
theorem stationaryC_strong_atZero {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(CChamber n, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ≥0), ∀ x : CChamber n,
      ‖(∫ y, f y ∂stationaryC n β t x) - f x‖ < ε := by
  have ht := Metric.tendsto_nhds.mp (tendsto_stationaryC0Operator_atZero hβ f) ε hε
  filter_upwards [ht] with t ht
  intro x
  rw [dist_eq_norm] at ht
  have hb := (stationaryC0Operator n hβ t f - f).toBCF.norm_coe_le_norm x
  change ‖stationaryC0Operator n hβ t f x - f x‖ ≤ ‖stationaryC0Operator n hβ t f - f‖ at hb
  simpa only [stationaryC0Operator_apply] using hb.trans_lt ht

/-- Every fixed stationary starting state has the required small-time limit. -/
theorem stationaryC_pointwise_atZero {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : C₀(CChamber n, ℝ)) (x : CChamber n) :
    Tendsto (fun t => ∫ y, f y ∂stationaryC n β t x) (𝓝 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [stationaryC_strong_atZero hβ f ε hε] with t ht
  simpa only [dist_eq_norm] using ht x


end
end LeanGateway
