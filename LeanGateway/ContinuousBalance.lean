module

public import LeanGateway.ContinuousDeterminant
public import LeanGateway.FellerTools
public import LeanGateway.SemigroupRelations
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace LeanGateway

private theorem weighted_affineGammaTerm {β x y : ℝ} (u v : ℝ≥0)
    (hv : 0 < (v : ℝ)) (huv : (u : ℝ) + (v : ℝ) = 1)
    (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    gammaDensity β x * (poissonMass ((((u / v : ℝ≥0) : ℝ)) * x) k *
        gammaDensity ((k : ℝ) + β) (y / (v : ℝ)) / (v : ℝ)) =
      ((((u : ℝ) / (v : ℝ)) ^ k /
        ((k.factorial : ℝ) * Real.Gamma β * Real.Gamma ((k : ℝ) + β) *
          (v : ℝ) ^ ((k : ℝ) + β - 1) * (v : ℝ))) *
        (x ^ ((k : ℝ) + β - 1) * y ^ ((k : ℝ) + β - 1))) *
      Real.exp (-((x + y) / (v : ℝ))) := by
  have hrate : -x + -((u : ℝ) / (v : ℝ) * x) + -(y / (v : ℝ)) =
      -((x + y) / (v : ℝ)) := by
    apply (mul_left_cancel₀ hv.ne' : ∀ {a b : ℝ}, (v : ℝ) * a = (v : ℝ) * b → a = b)
    field_simp
    linear_combination -x * huv
  have hexp : Real.exp (-x) * Real.exp (-((u : ℝ) / (v : ℝ) * x)) *
      Real.exp (-(y / (v : ℝ))) = Real.exp (-((x + y) / (v : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add, hrate]
  have hpow : x ^ (β - 1) * x ^ k = x ^ ((k : ℝ) + β - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    congr 1
    ring
  rw [gammaDensity, ite_eq_left hx, gammaDensity, ite_eq_left (div_pos hy hv),
    poissonMass, NNReal.coe_div, Real.div_rpow hy.le hv.le, mul_pow, ← hpow, ← hexp]
  ring

/-- Detailed balance for the scalar stationary Laguerre density. -/
theorem affineGammaDensity_detailedBalance {β x y : ℝ} (u v : ℝ≥0)
    (hv : 0 < v) (huv : (u : ℝ) + (v : ℝ) = 1) :
    gammaDensity β x * affineGammaDensity β u v x y =
      gammaDensity β y * affineGammaDensity β u v y x := by
  have hvR : 0 < (v : ℝ) := hv
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · rw [affineGammaDensity, affineGammaDensity, ← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [weighted_affineGammaTerm u v hvR huv hx hy, weighted_affineGammaTerm u v hvR huv hy hx]
      rw [add_comm y x, mul_comm (y ^ ((k : ℝ) + β - 1)) (x ^ ((k : ℝ) + β - 1))]
    · have hdy : ¬0 < y / (v : ℝ) := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hy) hvR.le)
      simp [affineGammaDensity, gammaDensity, hy, hdy]
  · have hdx : ¬0 < x / (v : ℝ) := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hvR.le)
    simp [affineGammaDensity, gammaDensity, hx, hdx]

private noncomputable def laguerreWeight {n : ℕ} (β : ℝ) (x : CChamber n) : ℝ :=
  vandermonde x.val ^ 2 * ∏ i, gammaDensity β (x.val i)

private noncomputable def laguerreJoint {n : ℕ} (β : ℝ) (u v : ℝ≥0)
    (x y : CChamber n) : ℝ :=
  ((u : ℝ) ^ degree n)⁻¹ * (vandermonde x.val * vandermonde y.val) *
    ((∏ i, gammaDensity β (x.val i)) *
      (Matrix.of fun i j : Fin n => affineGammaDensity β u v (x.val i) (y.val j)).det)

private theorem measurable_vandermonde_chamber (n : ℕ) :
    Measurable (fun x : CChamber n => vandermonde x.val) := by
  apply Continuous.measurable
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => ((continuous_apply i).comp continuous_subtype_val).pow _

private theorem measurable_gamma_rows {n : ℕ} (β : ℝ) :
    Measurable (fun x : CChamber n => ∏ i, gammaDensity β (x.val i)) :=
  Finset.measurable_prod _ fun i _ => (measurable_gammaDensity β).comp
    ((measurable_pi_apply i).comp measurable_subtype_coe)

private theorem measurable_affineGamma_joint (β : ℝ) (u v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => affineGammaDensity β u v p.1 p.2) := by
  apply Measurable.tsum
  intro k
  have hPois : Measurable (fun p : ℝ × ℝ => poissonMass (((u / v : ℝ≥0) : ℝ) * p.1) k) := by
    unfold poissonMass
    fun_prop
  exact (hPois.mul ((measurable_gammaDensity _).comp
    (measurable_snd.div_const (v : ℝ)))).div_const _

private theorem measurable_laguerreJoint {n : ℕ} (β : ℝ) (u v : ℝ≥0) :
    Measurable (Function.uncurry (laguerreJoint (n := n) β u v)) := by
  have hdet : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hMat : Measurable (fun p : CChamber n × CChamber n =>
      (Matrix.of fun i j : Fin n => affineGammaDensity β u v (p.1.val i) (p.2.val j)).det) := by
    have hcoord (i : Fin n) : Measurable (fun x : CChamber n => x.val i) :=
      (measurable_pi_apply i).comp measurable_subtype_coe
    apply hdet.measurable.comp
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    let pair (p : CChamber n × CChamber n) := (p.1.val i, p.2.val j)
    have hpair : Measurable pair :=
      ((hcoord i).comp measurable_fst).prodMk ((hcoord j).comp measurable_snd)
    exact (measurable_affineGamma_joint β u v).comp (f := pair) hpair
  exact (measurable_const.mul
    (((measurable_vandermonde_chamber n).comp measurable_fst).mul
      ((measurable_vandermonde_chamber n).comp measurable_snd))).mul
      (((measurable_gamma_rows β).comp measurable_fst).mul hMat)

private theorem laguerreJoint_symm {n : ℕ} {β : ℝ} (u v : ℝ≥0)
    (hv : 0 < v) (huv : (u : ℝ) + (v : ℝ) = 1) (x y : CChamber n) :
    laguerreJoint β u v x y = laguerreJoint β u v y x := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => affineGammaDensity β u v (x.val i) (y.val j)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => affineGammaDensity β u v (y.val i) (x.val j)
  let a (i : Fin n) := gammaDensity β (x.val i)
  let b (i : Fin n) := gammaDensity β (y.val i)
  have hMat : (Matrix.of fun i j => a i * A i j) = (Matrix.of fun i j => b i * B i j).transpose := by
    ext i j
    exact affineGammaDensity_detailedBalance u v hv huv
  have hdet : (∏ i, a i) * A.det = (∏ i, b i) * B.det := by
    rw [← Matrix.det_mul_column a A, ← Matrix.det_mul_column b B, hMat, Matrix.det_transpose]
  unfold laguerreJoint
  change ((u : ℝ) ^ degree n)⁻¹ * (vandermonde x.val * vandermonde y.val) *
    ((∏ i, a i) * A.det) = ((u : ℝ) ^ degree n)⁻¹ * (vandermonde y.val * vandermonde x.val) *
    ((∏ i, b i) * B.det)
  rw [hdet, mul_comm (vandermonde x.val) (vandermonde y.val)]

private theorem laguerreWeight_affineDensity {n : ℕ} (β : ℝ) (u v : ℝ≥0)
    (x y : CChamber n) (hx : CollisionFree x) :
    continuousDetDensity β u v x y * laguerreWeight β x = laguerreJoint β u v x y := by
  unfold continuousDetDensity laguerreWeight laguerreJoint
  field_simp [vandermonde_ne_zero hx]

private theorem laguerreJoint_zero_of_not_collisionFree {n : ℕ} (β : ℝ) (u v : ℝ≥0)
    (x : CChamber n) (hx : ¬ CollisionFree x) :
    laguerreWeight β x = 0 ∧ ∀ y, laguerreJoint β u v x y = 0 := by
  have hNI : ¬ Function.Injective x.val := fun hi => hx (x.property.1.strictMono_of_injective hi)
  have hV : vandermonde x.val = 0 := Matrix.det_vandermonde_eq_zero_iff.mpr
    (Function.not_injective_iff.mp hNI)
  simp [laguerreWeight, laguerreJoint, hV]

private theorem continuousAffine_apply_mul_weight {n : ℕ} {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (x : CChamber n) {s : Set (CChamber n)} (hs : MeasurableSet s) :
    continuousAffine n β u v x s * ENNReal.ofReal (laguerreWeight β x) =
      ∫⁻ y in s, ENNReal.ofReal (laguerreJoint β u v x y) ∂chamberVolume n := by
  by_cases hx : CollisionFree x
  · rw [continuousAffine_hasContinuousDetDensity hβ hu hv x hx, withDensity_apply _ hs,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    rw [← ENNReal.ofReal_mul
      (show 0 ≤ continuousDetDensity β u v x y from continuousDetDensity_nonneg hβ hu hv x y hx),
      laguerreWeight_affineDensity β u v x y hx]
  · obtain ⟨hw, hJ⟩ := laguerreJoint_zero_of_not_collisionFree β u v x hx
    simp [hw, hJ]

private theorem laguerreUnnormalized_invariant_affine (n : ℕ) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (huv : (u : ℝ) + (v : ℝ) = 1) :
    continuousAffine n β u v ∘ₘ laguerreUnnormalized n β = laguerreUnnormalized n β := by
  let K := continuousAffine n β u v
  let μ := chamberVolume n
  let J := laguerreJoint (n := n) β u v
  let w := laguerreWeight (n := n) β
  have hμ : SigmaFinite μ := by
    apply SigmaFinite.of_map μ measurable_subtype_coe.aemeasurable
    rw [show μ.map (fun x : CChamber n => x.val) =
      volume.restrict (closedChamber n) from chamberVolume_map n]
    infer_instance
  have hK := (continuousAffine_isFellerMarkov n hβ hu hv).1
  have hw : Measurable (ENNReal.ofReal ∘ w) := ENNReal.measurable_ofReal.comp
    (((measurable_vandermonde_chamber n).pow_const _).mul (measurable_gamma_rows β))
  ext s hs
  change (K ∘ₘ μ.withDensity (ENNReal.ofReal ∘ w)) s =
    (μ.withDensity (ENNReal.ofReal ∘ w)) s
  rw [Measure.bind_apply hs K.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw (K.measurable_coe hs), withDensity_apply _ hs]
  simp only [Pi.mul_apply, Function.comp_apply]
  calc
    _ = ∫⁻ x, ∫⁻ y in s, ENNReal.ofReal (J x y) ∂μ ∂μ :=
      lintegral_congr fun x => (mul_comm _ _).trans (continuousAffine_apply_mul_weight hβ hu hv x hs)
    _ = ∫⁻ y in s, ∫⁻ x, ENNReal.ofReal (J x y) ∂μ ∂μ :=
      lintegral_lintegral_swap
        (ENNReal.measurable_ofReal.comp (measurable_laguerreJoint β u v)).aemeasurable
    _ = ∫⁻ y in s, (K y Set.univ) * ENNReal.ofReal (w y) ∂μ := by
      apply lintegral_congr
      intro y
      have hswap : (∫⁻ x, ENNReal.ofReal (J x y) ∂μ) = ∫⁻ x, ENNReal.ofReal (J y x) ∂μ :=
        lintegral_congr fun x => congrArg ENNReal.ofReal (laguerreJoint_symm u v hv huv x y)
      rw [hswap]
      simpa only [Measure.restrict_univ] using
        (continuousAffine_apply_mul_weight hβ hu hv y MeasurableSet.univ).symm
    _ = _ := by simp

/-- The normalized Laguerre ensemble is invariant under the stationary continuous kernel. -/
theorem laguerre_isInvariant (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsInvariant (stationaryC n β) (laguerre n β) := by
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · simp [stationaryC]
  · have hdecay : decay t < 1 := by
      change Real.exp (-(t : ℝ)) < 1
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    have hv : 0 < 1 - decay t := tsub_pos_of_lt hdecay
    have huv : (decay t : ℝ) + ((1 - decay t : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_sub (decay_le_one t), NNReal.coe_one]
      ring
    rw [stationaryC, ite_eq_right ht.ne', laguerre, normalize, Measure.comp_smul,
      laguerreUnnormalized_invariant_affine n hβ (decay_pos t) hv huv]

end LeanGateway
