module

public import LeanGateway.GammaFeller
public import LeanGateway.PoissonBoundary
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory Topology ZeroAtInfty

namespace LeanGateway

theorem IsFellerMarkov.comp {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [BorelSpace C]
    {P : Kernel A B} {Q : Kernel B C}
    (hQ : IsFellerMarkov Q) (hP : IsFellerMarkov P) :
    IsFellerMarkov (Q ∘ₖ P) := by
  have := hQ.1
  have := hP.1
  refine ⟨inferInstance, fun f => ?_⟩
  obtain ⟨g, hg⟩ := hQ.2 f
  obtain ⟨h, hh⟩ := hP.2 g
  refine ⟨h, fun x => ?_⟩
  have hf : Integrable (fun z => f z) ((Q ∘ₖ P) x) :=
    f.toBCF.integrable (μ := (Q ∘ₖ P) x)
  rw [hh, Kernel.integral_comp hf]
  simp_rw [hg]

theorem dilationKernel_isFellerMarkov (n : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    IsFellerMarkov (dilationKernel n v) := by
  refine ⟨inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)), fun f => ?_⟩
  refine ⟨f.comp (dilateHomeomorph v hv).toCocompactMap, fun x => ?_⟩
  change f (dilate v x) = ∫ y, f y ∂(Kernel.deterministic (dilate v) (continuous_dilate v).measurable) x
  rw [Kernel.deterministic_apply]
  exact (integral_dirac _ _).symm

theorem continuousAffine_isFellerMarkov (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) : IsFellerMarkov (continuousAffine n β u v) :=
  ((dilationKernel_isFellerMarkov n hv).comp (gammaLink_isFellerMarkov n hβ)).comp
    (poissonLinkScaled_isFellerMarkov n (u / v) (div_pos hu hv))

/-- Singleton probabilities of a Feller kernel into a discrete space are continuous. -/
theorem IsFellerMarkov.continuous_apply_singleton {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] {P : Kernel A B} (hP : IsFellerMarkov P) (z : B) :
    Continuous (fun x => (P x).real {z}) := by
  let f : B → ℝ := ({z} : Set B).indicator (fun _ => 1)
  have hf : Tendsto f (cocompact B) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(isCompact_singleton : IsCompact ({z} : Set B)).compl_mem_cocompact] with y hy
    exact (Set.indicator_of_notMem hy _).symm
  let g : C₀(B, ℝ) := ⟨⟨f, continuous_of_discreteTopology⟩, hf⟩
  obtain ⟨h, hh⟩ := hP.2 g
  convert h.continuous using 1
  funext x
  change (P x).real {z} = h x
  rw [hh]
  change (P x).real {z} = ∫ y, f y ∂P x
  rw [integral_indicator (measurableSet_singleton z), setIntegral_const, smul_eq_mul, mul_one]

 
theorem proposition12 : Proposition12 :=
  ⟨fun n _ => poissonLink_isFellerMarkov n, fun n _ _ hβ => gammaLink_isFellerMarkov n hβ⟩

end LeanGateway
