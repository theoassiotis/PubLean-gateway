module

public import LeanGateway.ContinuousDeterminant
public import LeanGateway.FellerTools
public import LeanGateway.GatewayTimeOne
public import LeanGateway.ScalarGateway

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory ZeroAtInfty

namespace LeanGateway

private theorem continuousPoisson_product_eq {n : ℕ} (β : ℝ)
    (u v : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (x : CChamber n) (hx : CollisionFree x)
    (z : DChamber n) (y : CChamber n) :
    continuousDetDensity β u v x y * poissonLinkMass (dilate σ y) z =
      ((((u : ℝ) ^ degree n) * ((σ : ℝ) ^ degree n))⁻¹ *
        vandermonde (dReal z) / vandermonde x.val) *
      ExactSolIPS.andreiefIntegrand (fun i => affineGammaDensity β u v (x.val i))
        (fun j w => poissonMass ((σ : ℝ) * w) (z.val j)) y.val := by
  by_cases hy : CollisionFree y
  · have hV := vandermonde_ne_zero hy
    have hTranspose :
        (Matrix.of fun i j : Fin n => poissonMass ((σ : ℝ) * y.val i) (z.val j)) =
          (Matrix.of fun i j : Fin n => poissonMass ((σ : ℝ) * y.val j) (z.val i)).transpose :=
      rfl
    rw [continuousDetDensity, poissonLinkScaled_determinant n σ hσ y z hy,
      ExactSolIPS.andreiefIntegrand, hTranspose, Matrix.det_transpose, mul_inv_rev]
    field_simp [hV, vandermonde_ne_zero hx]
  · have hNI : ¬ Function.Injective y.val :=
      fun hi => hy (y.property.1.strictMono_of_injective hi)
    have hV : vandermonde y.val = 0 := Matrix.det_vandermonde_eq_zero_iff.mpr
      (Function.not_injective_iff.mp hNI)
    simp [continuousDetDensity, hV,
      ExactSolIPS.andreiefIntegrand_eq_zero_of_not_injective _ _ _ hNI]

private theorem continuousPoisson_integral {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u : ℝ≥0) {v σ : ℝ≥0} (hv : 0 < v) (hσ : 0 < σ)
    (x : CChamber n) (hx : CollisionFree x) (z : DChamber n) :
    Integrable (fun y => continuousDetDensity β u v x y * poissonLinkMass (dilate σ y) z)
      (chamberVolume n) ∧
    (∫ y, continuousDetDensity β u v x y * poissonLinkMass (dilate σ y) z ∂(chamberVolume n)) =
      ((((u : ℝ) ^ degree n) * ((σ : ℝ) ^ degree n))⁻¹ *
        vandermonde (dReal z) / vandermonde x.val) *
        (Matrix.of fun i j : Fin n => ∫ w in Ioi (0 : ℝ),
          affineGammaDensity β u v (x.val i) w * poissonMass ((σ : ℝ) * w) (z.val j)).det := by
  let f (i : Fin n) := affineGammaDensity β u v (x.val i)
  let g (j : Fin n) (w : ℝ) := poissonMass ((σ : ℝ) * w) (z.val j)
  let c := (((u : ℝ) ^ degree n) * ((σ : ℝ) ^ degree n))⁻¹ *
    vandermonde (dReal z) / vandermonde x.val
  obtain ⟨hi, he⟩ := chamber_andreief f g (fun i j =>
    integrableOn_affineGammaDensity_poissonMass hβ u hv (x.property.2 i) σ (z.val j))
  have hProduct :
      (fun y : CChamber n => continuousDetDensity β u v x y * poissonLinkMass (dilate σ y) z) =
      fun y => c * ExactSolIPS.andreiefIntegrand f g y.val :=
    funext (continuousPoisson_product_eq β u v hσ x hx z)
  rw [hProduct, integral_const_mul, he]
  exact ⟨hi.const_mul c, rfl⟩

private theorem hasSum_poisson_affineDiscrete {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x)
    (u d : ℝ≥0) (hu : (u : ℝ) ≤ 1 + (d : ℝ)) (m : ℕ) :
    HasSum (fun k : ℕ => poissonMass x k * affineDiscreteMass β u d k m)
      (∑' k, poissonMass x k * affineDiscreteMass β u d k m) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (poissonMass_nonneg hx k) (affineDiscreteMass_nonneg hβ u d hu k m))
    (fun k => ?_) (hasSum_poissonMass x).summable
  have hk := hasSum_affineDiscreteMass hβ u d k
  have hm : affineDiscreteMass β u d k m ≤ 1 := by
    rw [← hk.tsum_eq]
    exact hk.summable.le_tsum m (fun i _ => affineDiscreteMass_nonneg hβ u d hu k i)
  exact mul_le_of_le_one_right (poissonMass_nonneg hx k) hm

private theorem hasSum_poissonDiscrete_comp {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : (u : ℝ) ≤ 1 + (d : ℝ)) {σ : ℝ≥0} (hσ : 0 < σ)
    (x : CChamber n) (hx : CollisionFree x) (z : DChamber n) :
    HasSum (fun y : DChamber n => poissonLinkMass (dilate σ x) y * discreteAffineDensity β u d y z)
      (((((u : ℝ) ^ degree n) * ((σ : ℝ) ^ degree n))⁻¹ *
        vandermonde (dReal z) / vandermonde x.val) *
        (Matrix.of fun i j : Fin n => ∑' k : ℕ, poissonMass ((σ : ℝ) * x.val i) k *
          affineDiscreteMass β u d k (z.val j)).det) := by
  have h := DetStructures.KM.CountableCauchyBinet.determinant_comp
    (fun (i : Fin n) (k : ℕ) => poissonMass ((σ : ℝ) * x.val i) k)
    (fun (k : ℕ) (j : Fin n) => affineDiscreteMass β u d k (z.val j))
    (Matrix.of fun i j : Fin n => ∑' k : ℕ, poissonMass ((σ : ℝ) * x.val i) k *
      affineDiscreteMass β u d k (z.val j))
    (fun i j => hasSum_poisson_affineDiscrete hβ (mul_nonneg σ.property (x.property.2 i)) u d hu _)
    (fun y : DChamber n => mul_nonneg (det_poissonMass_nonneg (dilate σ x) y)
      (affineDiscreteMass_totallyNonneg hβ u d hu y.property z.property))
  convert h.mul_left (((u : ℝ) ^ degree n * (σ : ℝ) ^ degree n)⁻¹ *
    vandermonde (dReal z) / vandermonde x.val) using 1
  funext y
  rw [poissonLinkScaled_determinant n σ hσ x y hx, discreteAffineDensity, mul_inv_rev]
  field_simp [vandermonde_ne_zero hx, discrete_vandermonde_ne_zero y]

/-- The forward scalar intertwining lifts on collision-free starts by ordered
Andréief and countable Cauchy–Binet, with the Vandermonde factors cancelling. -/
theorem forward_gateway_of_collisionFree {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v σ : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (hσ : 0 < σ)
    (huv : (u : ℝ) ≤ 1 + (σ : ℝ) * (v : ℝ))
    (x : CChamber n) (hx : CollisionFree x) (z : DChamber n) :
    (poissonLinkScaled n σ ∘ₖ continuousAffine n β u v) x {z} =
    (discreteAffine n β u (σ * v) ∘ₖ poissonLinkScaled n σ) x {z} := by
  have hle : (u : ℝ) ≤ 1 + ((σ * v : ℝ≥0) : ℝ) := by simpa only [NNReal.coe_mul] using huv
  have hNonneg (y : CChamber n) : 0 ≤ continuousDetDensity β u v x y :=
    continuousDetDensity_nonneg hβ hu hv x y hx
  obtain ⟨hi, hIntegral⟩ := continuousPoisson_integral hβ u hv hσ x hx z
  have hSum := hasSum_poissonDiscrete_comp hβ u (σ * v) hle hσ x hx z
  have hEntries (i j : Fin n) :
      (∫ w in Ioi (0 : ℝ), affineGammaDensity β u v (x.val i) w *
        poissonMass ((σ : ℝ) * w) (z.val j)) =
      ∑' k : ℕ, poissonMass ((σ : ℝ) * x.val i) k * affineDiscreteMass β u (σ * v) k (z.val j) :=
    scalar_forward_gateway hβ u hv (x.property.2 i) σ huv (z.val j)
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton z),
    Kernel.comp_apply' _ _ _ (measurableSet_singleton z)]
  simp only [poissonLinkScaled_apply, poissonLink_singleton, discreteAffine_singleton]
  rw [continuousAffine_hasContinuousDetDensity hβ hu hv x hx, poissonLink_apply]
  have hMeas : Measurable (continuousDetDensity β u v x) := by
    have heq := funext fun y => poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx
    rw [← heq]
    exact measurable_const.mul ((measurable_poissonGammaDensity β _).comp (continuous_dilate _).measurable)
  rw [lintegral_withDensity_eq_lintegral_mul _
      (f := fun y => ENNReal.ofReal (continuousDetDensity β u v x y))
      (ENNReal.measurable_ofReal.comp hMeas)
      (g := fun y => ENNReal.ofReal (poissonLinkMass (dilate σ y) z))
      (ENNReal.measurable_ofReal.comp ((continuous_poissonLinkMass z).comp (continuous_dilate σ)).measurable),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _), lintegral_count]
  simp only [Pi.mul_apply]
  simp_rw [← ENNReal.ofReal_mul (hNonneg _), ← ENNReal.ofReal_mul (poissonLinkMass_nonneg (dilate σ x) _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (hNonneg y) (poissonLinkMass_nonneg (dilate σ y) z)),
    ← ENNReal.ofReal_tsum_of_nonneg (fun y =>
      mul_nonneg (poissonLinkMass_nonneg (dilate σ x) y)
        (discreteAffineDensity_nonneg hβ u (σ * v) hle y z)) hSum.summable,
    hIntegral, hSum.tsum_eq]
  simp only [hEntries]

/-- The closed-chamber forward intertwining, including all collision strata. -/
theorem forward_gateway {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v σ : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (hσ : 0 < σ)
    (huv : (u : ℝ) ≤ 1 + (σ : ℝ) * (v : ℝ))
    (hDiscrete : IsFellerMarkov (discreteAffine n β u (σ * v))) :
    poissonLinkScaled n σ ∘ₖ continuousAffine n β u v =
      discreteAffine n β u (σ * v) ∘ₖ poissonLinkScaled n σ := by
  let P := poissonLinkScaled n σ ∘ₖ continuousAffine n β u v
  let Q := discreteAffine n β u (σ * v) ∘ₖ poissonLinkScaled n σ
  have hLink := poissonLinkScaled_isFellerMarkov n σ hσ
  have hP : IsFellerMarkov P := hLink.comp (continuousAffine_isFellerMarkov n hβ hu hv)
  have hQ : IsFellerMarkov Q := hDiscrete.comp hLink
  have := hP.1
  have := hQ.1
  apply Kernel.ext
  intro x
  apply Measure.ext_of_singleton
  intro z
  have hReal := (hP.continuous_apply_singleton z).ext_on (dense_collisionFree n)
    (hQ.continuous_apply_singleton z) (fun x hx =>
      congrArg ENNReal.toReal (forward_gateway_of_collisionFree hβ hu hv hσ huv x hx z))
  have hmass := congrArg ENNReal.ofReal (congrFun hReal x)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hmass

end LeanGateway
