import LeanGateway.WishartBoundary
import LeanGateway.WishartSemigroupAlgebra
import LeanGateway.Statements
import LeanGateway.DiscreteFellerBridge
import ISDE.Intertwiners.LinkFellerCriterion

namespace LeanGateway.WishartFeller

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder BigOperators ENNReal NNReal Topology ZeroAtInfty Matrix.Norms.Elementwise
open WishartLaplaceUniqueness WishartBoundary WishartAffine
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Trace is a proper exhaustion of the actual positive semidefinite cone. -/
theorem tendsto_traceReal_cocompact (n : ℕ) :
    Tendsto (@traceReal n) (cocompact (PSDCone n)) atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [(isCompact_trace_sublevel (n := n) R).compl_mem_cocompact] with X hX
  change ¬ traceReal X ≤ R at hX
  exact (lt_of_not_ge hX).le

private theorem trace_laplace_one {n : ℕ} (K : Kernel (PSDCone n) (PSDCone n))
    [IsMarkovKernel K] {a u v : ℝ} (hv : 0 ≤ v)
    (hL : ∀ X, HasAffineLaplace a u v X (K X).toProbabilityMeasure) (X : PSDCone n) :
    (∫ Y, Real.exp (-traceReal Y) ∂K X) =
      ((1 + v) ^ n) ^ (-a) * Real.exp (-(u / (1 + v) * traceReal X)) := by
  have h := hL X (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.PosSemidef.one
  have hden : 1 + v * 1 ≠ 0 := by positivity
  have he (Y : PSDCone n) : laplaceTest (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.PosSemidef.one Y =
      Real.exp (-traceReal Y) := by simp [laplaceTest, traceReal]
  simp only [he] at h
  rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : ℝ) • 1 from (one_smul ℝ _).symm,
    laplace_scalar a u v 1 hden] at h
  simpa only [Measure.coe_toProbabilityMeasure, mul_one, one_mul, one_div, traceReal, mul_assoc, div_eq_mul_inv] using h

/-- Positive attenuation forces escape from every compact matrix target set. -/
theorem compact_escape_of_hasAffineLaplace {n : ℕ}
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    {a u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hL : ∀ X, HasAffineLaplace a u v X (K X).toProbabilityMeasure)
    {C : Set (PSDCone n)} (hC : IsCompact C) :
    Tendsto (fun X => (K X).real C) (cocompact _) (𝓝 0) := by
  obtain ⟨R, hR⟩ := (hC.image continuous_traceReal).bddAbove
  let c := Real.exp R * ((1 + v) ^ n) ^ (-a)
  have hbound (X : PSDCone n) : (K X).real C ≤ c * Real.exp (-(u / (1 + v) * traceReal X)) := by
    have ht := trace_lower_tail_from_laplace (K X) (by norm_num : (0 : ℝ) < 1) R
    simp only [neg_mul, one_mul] at ht
    rw [trace_laplace_one K hv hL X] at ht
    have hsubset : C ⊆ {Y : PSDCone n | traceReal Y ≤ R} := fun Y hY => hR (mem_image_of_mem _ hY)
    have hmeasure : (K X).real C ≤ (K X).real {Y : PSDCone n | traceReal Y ≤ R} :=
      measureReal_mono hsubset (measure_ne_top _ _)
    have hpos : 0 < Real.exp (-R) := Real.exp_pos _
    have hdiv : (K X).real {Y : PSDCone n | traceReal Y ≤ R} ≤
        (((1 + v) ^ n) ^ (-a) * Real.exp (-(u / (1 + v) * traceReal X))) / Real.exp (-R) :=
      (le_div_iff₀ hpos).mpr (by nlinarith [ht])
    have hexp : (Real.exp (-R))⁻¹ = Real.exp R := by rw [← Real.exp_neg, neg_neg]
    calc
      _ ≤ (K X).real {Y : PSDCone n | traceReal Y ≤ R} := hmeasure
      _ ≤ (((1 + v) ^ n) ^ (-a) * Real.exp (-(u / (1 + v) * traceReal X))) / Real.exp (-R) := hdiv
      _ = _ := by rw [div_eq_mul_inv, hexp]; ring
  have hdecay : Tendsto (fun X : PSDCone n => Real.exp (-(u / (1 + v) * traceReal X)))
      (cocompact _) (𝓝 0) := by
    have hp : 0 < u / (1 + v) := div_pos hu (by positivity)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_traceReal_cocompact n).const_mul_atTop hp))
  apply squeeze_zero (fun X => ENNReal.toReal_nonneg) hbound
  simpa using hdecay.const_mul c

/-- Any Markov matrix kernel with the affine Wishart transform is Feller at positive attenuation. -/
theorem isFellerMarkov_of_hasAffineLaplace {n : ℕ}
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    {a u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hL : ∀ X, HasAffineLaplace a u v X (K X).toProbabilityMeasure) : IsFellerMarkov K := by
  refine ⟨inferInstance, ?_⟩
  exact ISDE.preservesC0_of_compact_escape K
    (continuous_of_hasAffineLaplace hu.le hv _ hL)
    (fun _ hC => compact_escape_of_hasAffineLaplace K hu hv hL hC)

/-- Uniformly bounded nonnegative affine parameters and starting traces give tight matrix laws. -/
theorem affine_laws_tight_of_parameter_bounds {n : ℕ} {a U V M : ℝ}
    (ha : 0 ≤ a) (hU : 0 ≤ U) (hV : 0 ≤ V) (_hM : 0 ≤ M)
    {F : Set (ProbabilityMeasure (PSDCone n))}
    (hF : ∀ μ ∈ F, ∃ (u v : ℝ) (X : PSDCone n),
      0 ≤ u ∧ u ≤ U ∧ 0 ≤ v ∧ v ≤ V ∧ traceReal X ≤ M ∧ HasAffineLaplace a u v X μ) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (PSDCone n)) : Measure (PSDCone n)) | μ ∈ F} := by
  let L := fun s : ℝ => ((1 + V * s) ^ n) ^ (-a) * Real.exp (-(U * s * M))
  have hCont : ContinuousAt L 0 := by
    have hc : ContinuousAt (fun s : ℝ => (1 + V * s) ^ n) 0 := by fun_prop
    apply (hc.rpow_const (Or.inl (by simp))).mul
    exact Real.continuous_exp.continuousAt.comp (by fun_prop)
  apply laws_tight_of_trace_laplace_lower L hCont (by simp [L])
  intro μ hμ s hs
  obtain ⟨u, v, X, hu, huU, hv, hvV, hXM, hLap⟩ := hF μ hμ
  let S : Matrix (Fin n) (Fin n) ℂ := s • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul hs
  have hd : 0 < 1 + v * s := by positivity
  have hdV : 0 < 1 + V * s := by positivity
  have he (Y : PSDCone n) : laplaceTest S hS Y = Real.exp (-s * traceReal Y) := by
    change Real.exp (-(Y.val * S).trace.re) = _
    simp only [S, mul_smul_comm, mul_one, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, traceReal, neg_mul]
  have htrace := hLap S hS
  simp only [he] at htrace
  rw [htrace, laplace_scalar a u v s hd.ne']
  have hbase : (1 + v * s) ^ n ≤ (1 + V * s) ^ n := by
    apply pow_le_pow_left₀ hd.le
    nlinarith
  have hpref : ((1 + V * s) ^ n) ^ (-a) ≤ ((1 + v * s) ^ n) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos hd n) hbase (neg_nonpos.mpr ha)
  have hfrac : s / (1 + v * s) ≤ s := (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg hv (sq_nonneg s)])
  have hfrac0 : 0 ≤ s / (1 + v * s) := div_nonneg hs hd.le
  have hc1 : u * (s / (1 + v * s)) ≤ U * s := mul_le_mul huU hfrac hfrac0 hU
  have hc2 : u * (s / (1 + v * s)) * traceReal X ≤ U * s * M :=
    mul_le_mul hc1 hXM (traceReal_nonneg X) (mul_nonneg hU hs)
  exact mul_le_mul hpref (Real.exp_le_exp.mpr (neg_le_neg hc2)) (Real.exp_nonneg _)
    (Real.rpow_nonneg (pow_nonneg hd.le n) _)

/-- The matrix affine transform tends to the deterministic start transform at `(u,v)=(1,0)`. -/
theorem tendsto_affineLaplace_at_identity {n : ℕ} {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} (hu : Tendsto u l (𝓝 1)) (hv : Tendsto v l (𝓝 0))
    (a : ℝ) (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun i => laplace a (u i) (v i) X.val S) l
      (𝓝 (Real.exp (-(X.val * S).trace.re))) := by
  have hden : Tendsto (fun i => denominator (v i) S) l (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    simpa only [denominator, zero_smul, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : Matrix (Fin n) (Fin n) ℂ)) l (𝓝 1)).add
        (hv.smul (tendsto_const_nhds (x := S)))
  have hinv0 : ContinuousAt (Inv.inv : Matrix (Fin n) (Fin n) ℂ → _) 1 :=
    continuousAt_matrix_inv _ (by
      have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [Matrix.det_one, he]
      exact continuousAt_inv₀ (show (1 : ℂ) ≠ 0 from one_ne_zero))
  have hinv := hinv0.tendsto.comp hden
  have hric : Tendsto (fun i => affineRiccati (u i) (v i) S) l (𝓝 S) := by
    simpa only [affineRiccati, riccati, Function.comp_apply, inv_one, mul_one, one_smul] using
      hu.smul ((tendsto_const_nhds (x := S)).mul hinv)
  have hdet : Tendsto (fun i => (denominator (v i) S).det.re) l (𝓝 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp
      ((continuous_id.matrix_det.continuousAt).tendsto.comp hden) using 1
    · rfl
    · simp only [id_eq, Matrix.det_one, Complex.one_re]
  have hpref : Tendsto (fun i => prefactor a (v i) S) l (𝓝 1) := by
    simpa only [prefactor, Real.one_rpow] using hdet.rpow_const (Or.inl (show (1 : ℝ) ≠ 0 from one_ne_zero))
  have hrest : Tendsto (fun i => Real.exp (-(X.val * affineRiccati (u i) (v i) S).trace.re)) l
      (𝓝 (Real.exp (-(X.val * S).trace.re))) := by
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_re.continuousAt.tendsto.comp
        ((continuous_id.matrix_trace.continuousAt).tendsto.comp
          ((tendsto_const_nhds (x := X.val)).mul hric))).neg)
  simpa only [laplace, one_mul] using hpref.mul hrest

/-- Affine matrix laws converge weakly to their deterministic start as `(u,v)→(1,0)`. -/
theorem tendsto_probability_of_affine_parameters {n : ℕ} {ι : Type*} {l : Filter ι}
    {a : ℝ} (ha : 0 ≤ a) (X : PSDCone n) (u v : ι → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i)
    (hu : Tendsto u l (𝓝 1)) (hv : Tendsto v l (𝓝 0))
    (F : ι → ProbabilityMeasure (PSDCone n))
    (hF : ∀ i, HasAffineLaplace a (u i) (v i) X (F i)) :
    Tendsto F l (𝓝 (Measure.dirac X).toProbabilityMeasure) := by
  let C : Set (ProbabilityMeasure (PSDCone n)) :=
    {ν | ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 2 ∧ 0 ≤ v ∧ v ≤ 1 ∧ HasAffineLaplace a u v X ν}
  have hC : IsCompact (closure C) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply affine_laws_tight_of_parameter_bounds (U := 2) (V := 1) (M := traceReal X)
      ha (by norm_num) (by norm_num) (traceReal_nonneg X)
    intro μ hμ
    obtain ⟨u, v, hu0, hu2, hv0, hv1, hμL⟩ := hμ
    exact ⟨u, v, X, hu0, hu2, hv0, hv1, le_rfl, hμL⟩
  apply hC.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hu.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hv.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with i hiU hiV
    exact subset_closure ⟨u i, v i, hu0 i, hiU.le, hv0 i, hiV.le, hF i⟩
  · intro μ hμ hcluster
    have hlim : HasMatrixLaplace (fun S : Matrix (Fin n) (Fin n) ℂ =>
        Real.exp (-(X.val * S).trace.re)) μ :=
      hasMatrixLaplace_of_cluster hF (fun S _ => tendsto_affineLaplace_at_identity hu hv a X S) hcluster
    apply matrixLaplace_unique hlim
    intro S hS
    change (∫ Y, Real.exp (-(Y.val * S).trace.re) ∂Measure.dirac X) = _
    rw [integral_dirac]

/-- The fixed-time Wishart Feller criterion in the common kernel-transform formulation. -/
theorem isFellerMarkov_of_hasAffineKernelLaplace {n : ℕ}
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    {a u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hL : HasAffineKernelLaplace a u v K) :
    IsFellerMarkov K :=
  isFellerMarkov_of_hasAffineLaplace K hu hv (fun X S hS => hL X S hS)

/-- Weak affine convergence yields the pointwise C₀ continuity needed for spectral descent. -/
theorem pointwise_atZero_of_hasAffineKernelLaplace {n : ℕ}
    (P : ℝ≥0 → Kernel (PSDCone n) (PSDCone n)) (hMarkov : ∀ t, IsMarkovKernel (P t))
    {a : ℝ} (ha : 0 ≤ a) (u v : ℝ≥0 → ℝ)
    (hu0 : ∀ t, 0 ≤ u t) (hv0 : ∀ t, 0 ≤ v t)
    (hu : Tendsto u (𝓝 0) (𝓝 1)) (hv : Tendsto v (𝓝 0) (𝓝 0))
    (hL : ∀ t, HasAffineKernelLaplace a (u t) (v t) (P t))
    (f : C₀(PSDCone n, ℝ)) (X : PSDCone n) :
    Tendsto (fun t => ∫ Y, f Y ∂P t X) (𝓝 0) (𝓝 (f X)) := by
  let F := fun t : ℝ≥0 => letI := hMarkov t; (P t X).toProbabilityMeasure
  have hweak := tendsto_probability_of_affine_parameters ha X u v hu0 hv0 hu hv F
    (fun t S hS => hL t X S hS)
  have htest := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.toBCF).continuousAt.tendsto.comp hweak
  convert htest using 1
  · funext t
    rfl
  · simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
    rfl

/-- Any critical matrix Markov semigroup with the exact Wishart Laplace transform is Feller. -/
theorem critical_isFellerMarkovSemigroup_of_hasAffineKernelLaplace {n : ℕ}
    (P : ℝ≥0 → Kernel (PSDCone n) (PSDCone n)) (hMarkov : ∀ t, IsMarkovKernel (P t))
    (hzero : P 0 = Kernel.id) (hcomp : ∀ s t, P (s + t) = P t ∘ₖ P s)
    {a : ℝ} (ha : 0 ≤ a) (hL : ∀ t : ℝ≥0, HasAffineKernelLaplace a 1 (t : ℝ) (P t)) :
    IsFellerMarkovSemigroup P := by
  let : WeaklyLocallyCompactSpace (PSDCone n) :=
    (isClosed_psdCone n).isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace
  let : LocallyCompactSpace (PSDCone n) := WeaklyLocallyCompactSpace.locallyCompactSpace
  apply isFellerMarkovSemigroup_of_pointwise P hzero hcomp
  · intro t
    let := hMarkov t
    exact isFellerMarkov_of_hasAffineKernelLaplace (P t) (by norm_num) t.property (hL t)
  · intro f X
    exact pointwise_atZero_of_hasAffineKernelLaplace P hMarkov ha (fun _ => 1) (fun t => t)
      (fun _ => zero_le_one) (fun t => t.property) tendsto_const_nhds
      (by simpa using NNReal.continuous_coe.tendsto (0 : ℝ≥0)) hL f X

private theorem stationary_u_tendsto :
    Tendsto (fun t : ℝ≥0 => (decay t : ℝ)) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ≥0 => Real.exp (-(t : ℝ))) := by fun_prop
  change Tendsto (fun t : ℝ≥0 => Real.exp (-(t : ℝ))) (𝓝 0) (𝓝 1)
  simpa only [NNReal.coe_zero, neg_zero, Real.exp_zero] using hc.tendsto 0

private theorem stationary_v_tendsto :
    Tendsto (fun t : ℝ≥0 => ((1 - decay t : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 0) := by
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub stationary_u_tendsto using 1
  · funext t
    exact NNReal.coe_sub (decay_le_one t)
  · simp

 
theorem stationary_isFellerMarkovSemigroup_of_hasAffineKernelLaplace {n : ℕ}
    (P : ℝ≥0 → Kernel (PSDCone n) (PSDCone n)) (hMarkov : ∀ t, IsMarkovKernel (P t))
    (hzero : P 0 = Kernel.id) (hcomp : ∀ s t, P (s + t) = P t ∘ₖ P s)
    {a : ℝ} (ha : 0 ≤ a)
    (hL : ∀ t : ℝ≥0, HasAffineKernelLaplace a (decay t : ℝ)
      ((1 - decay t : ℝ≥0) : ℝ) (P t)) : IsFellerMarkovSemigroup P := by
  let : WeaklyLocallyCompactSpace (PSDCone n) :=
    (isClosed_psdCone n).isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace
  let : LocallyCompactSpace (PSDCone n) := WeaklyLocallyCompactSpace.locallyCompactSpace
  apply isFellerMarkovSemigroup_of_pointwise P hzero hcomp
  · intro t
    let := hMarkov t
    exact isFellerMarkov_of_hasAffineKernelLaplace (P t) (show (0 : ℝ) < decay t from decay_pos t)
      (NNReal.coe_nonneg _) (hL t)
  · intro f X
    exact pointwise_atZero_of_hasAffineKernelLaplace P hMarkov ha
      (fun t => (decay t : ℝ)) (fun t => ((1 - decay t : ℝ≥0) : ℝ))
      (fun t => NNReal.coe_nonneg _) (fun t => NNReal.coe_nonneg _)
      stationary_u_tendsto stationary_v_tendsto hL f X

/-- Critical affine Wishart transforms supply the legacy ISDE Feller hypothesis for spectral descent. -/
theorem critical_isFeller_of_hasAffineKernelLaplace {n : ℕ}
    (P : ISDE.MarkovSemigroup (PSDCone n)) {a : ℝ} (ha : 0 ≤ a)
    (hL : ∀ t : ℝ≥0, HasAffineKernelLaplace a 1 (t : ℝ) (P.kernel t)) : ISDE.IsFeller P := by
  refine ⟨?_, ?_⟩
  · intro t f
    let := P.markov t
    exact (isFellerMarkov_of_hasAffineKernelLaplace (P.kernel t) (by norm_num) t.property (hL t)).2 f
  · intro f X
    exact pointwise_atZero_of_hasAffineKernelLaplace P.kernel P.markov ha (fun _ => 1) (fun t => t)
      (fun _ => zero_le_one) (fun t => t.property) tendsto_const_nhds
      (by simpa using NNReal.continuous_coe.tendsto (0 : ℝ≥0)) hL f X

/-- Stationary affine Wishart transforms supply the legacy ISDE Feller hypothesis for spectral descent. -/
theorem stationary_isFeller_of_hasAffineKernelLaplace {n : ℕ}
    (P : ISDE.MarkovSemigroup (PSDCone n)) {a : ℝ} (ha : 0 ≤ a)
    (hL : ∀ t : ℝ≥0, HasAffineKernelLaplace a (decay t : ℝ)
      ((1 - decay t : ℝ≥0) : ℝ) (P.kernel t)) : ISDE.IsFeller P := by
  refine ⟨?_, ?_⟩
  · intro t f
    let := P.markov t
    exact (isFellerMarkov_of_hasAffineKernelLaplace (P.kernel t)
      (show (0 : ℝ) < decay t from decay_pos t) (NNReal.coe_nonneg _) (hL t)).2 f
  · intro f X
    exact pointwise_atZero_of_hasAffineKernelLaplace P.kernel P.markov ha
      (fun t => (decay t : ℝ)) (fun t => ((1 - decay t : ℝ≥0) : ℝ))
      (fun t => NNReal.coe_nonneg _) (fun t => NNReal.coe_nonneg _)
      stationary_u_tendsto stationary_v_tendsto hL f X

end
end LeanGateway.WishartFeller
