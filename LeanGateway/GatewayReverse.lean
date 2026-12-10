module

public import LeanGateway.ScalarReverse
public import LeanGateway.ContinuousDeterminant
public import LeanGateway.DiscreteDeterminant
public import LeanGateway.SemigroupRelations

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory

namespace LeanGateway

private instance chamberVolume_sigmaFinite (n : ℕ) : SigmaFinite (chamberVolume n) := by
  apply SigmaFinite.of_map (chamberVolume n) measurable_subtype_coe.aemeasurable
  rw [chamberVolume_map]
  infer_instance

private theorem ae_chamber_coords {n : ℕ} {P : ℝ → Prop}
    (hP : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), P z) :
    ∀ᵐ y ∂chamberVolume n, ∀ j : Fin n, P (y.val j) := by
  let μ := volume.restrict (Ici (0 : ℝ))
  have hP' : ∀ᵐ z ∂μ, P z := by
    simpa only [μ, ← restrict_Ioi_eq_restrict_Ici] using hP
  have hpi : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => μ), ∀ j, P (y j) :=
    ae_all_iff.mpr (fun j => Measure.tendsto_eval_ae_ae.eventually hP')
  have hPi : Measure.pi (fun _ : Fin n => μ) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ : Fin n => Ici (0 : ℝ)) :=
    (Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ : Fin n => Ici (0 : ℝ))).symm
  have hc : MeasurableSet (closedChamber n) := (isClosed_closedChamber n).measurableSet
  have hsub : closedChamber n ⊆ Set.univ.pi (fun _ : Fin n => Ici (0 : ℝ)) := by
    intro y hy
    exact fun j _ => hy.2 j
  have hr : ∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ)).restrict (closedChamber n), ∀ j, P (y j) :=
    ae_restrict_of_ae hpi
  rw [hPi, Measure.restrict_restrict hc, Set.inter_eq_left.mpr hsub] at hr
  exact (ae_restrict_iff_subtype hc).mp hr

private theorem gamma_shift_factorial_lower {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Real.Gamma (β + 1) * (k.factorial : ℝ) ≤ Real.Gamma (β + ((k + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := Real.Gamma_pos_of_pos (show 0 < β + ((k + 1 : ℕ) : ℝ) by positivity)
    rw [show β + ((k + 1 + 1 : ℕ) : ℝ) = (β + ((k + 1 : ℕ) : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (s := β + ((k + 1 : ℕ) : ℝ)) (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((k : ℝ) + 1) * (Real.Gamma (β + 1) * (k.factorial : ℝ)) := by ring
      _ ≤ ((k : ℝ) + 1) * Real.Gamma (β + ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (β + ((k : ℝ) + 1)) * Real.Gamma (β + ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hg.le
      _ = _ := by simp only [Nat.cast_add, Nat.cast_one]

private theorem summable_gammaDensity_nat_shift {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    Summable (fun m : ℕ => gammaDensity ((m : ℝ) + β) y) := by
  by_cases hy : 0 < y
  · let C := y ^ (β - 1) * Real.exp (-y) / Real.Gamma (β + 1)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hs := NormedSpace.expSeries_div_hasSum_exp y
    simp only [← Real.exp_eq_exp_ℝ] at hs
    have ht : Summable (fun k : ℕ => gammaDensity (((k + 1 : ℕ) : ℝ) + β) y) := by
      apply Summable.of_nonneg_of_le (fun k => gammaDensity_nonneg (by positivity) y) _
        (hs.summable.mul_left (C * y))
      intro k
      have hg := gamma_shift_factorial_lower hβ k
      have hgpos : 0 < Real.Gamma (β + 1) * (k.factorial : ℝ) := by positivity
      unfold gammaDensity
      rw [ite_eq_left hy, show (((k + 1 : ℕ) : ℝ) + β - 1) = (β - 1) + ((k + 1 : ℕ) : ℝ) by ring,
        Real.rpow_add hy, Real.rpow_natCast]
      calc
        _ ≤ y ^ (β - 1) * y ^ (k + 1) * Real.exp (-y) /
            (Real.Gamma (β + 1) * (k.factorial : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) hgpos
          simpa [add_comm β] using hg
        _ = _ := by dsimp [C]; rw [pow_succ]; ring
    exact Summable.comp_nat_add (f := fun m : ℕ => gammaDensity ((m : ℝ) + β) y) (k := 1) ht
  · simp [gammaDensity, hy]

private theorem summable_discrete_gamma {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) (a : ℕ) (y : ℝ) :
    Summable (fun m => affineDiscreteMass β 1 t a m * gammaDensity ((m : ℝ) + β) y) := by
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg
    (affineDiscreteMass_nonneg hβ 1 t (by simp) a m) (gammaDensity_nonneg (by positivity) y)) _
    (summable_gammaDensity_nat_shift hβ y)
  intro m
  have h := hasSum_affineDiscreteMass hβ 1 t a
  have hm : affineDiscreteMass β 1 t a m ≤ 1 := by
    rw [← h.tsum_eq]
    exact h.summable.le_tsum m (fun k hk => affineDiscreteMass_nonneg hβ 1 t (by simp) a k)
  exact mul_le_of_le_one_left (gammaDensity_nonneg (by positivity) y) hm


private theorem hasSum_discreteGamma_comp {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (t : ℝ≥0) (a : DChamber n) (y : CChamber n) :
    HasSum (fun z : DChamber n => discreteAffineDensity β 1 t a z * gammaLinkDensity β z y)
      (vandermonde y.val / vandermonde (dReal a) *
        (Matrix.of fun i j : Fin n => ∑' m : ℕ,
          affineDiscreteMass β 1 t (a.val i) m * gammaDensity ((m : ℝ) + β) (y.val j)).det) := by
  have h := DetStructures.KM.CountableCauchyBinet.determinant_comp
    (fun (i : Fin n) (m : ℕ) => affineDiscreteMass β 1 t (a.val i) m)
    (fun (m : ℕ) (j : Fin n) => gammaDensity ((m : ℝ) + β) (y.val j))
    (Matrix.of fun i j : Fin n => ∑' m : ℕ,
      affineDiscreteMass β 1 t (a.val i) m * gammaDensity ((m : ℝ) + β) (y.val j))
    (fun i j => (summable_discrete_gamma hβ t (a.val i) (y.val j)).hasSum)
    (fun z : DChamber n => mul_nonneg
      (affineDiscreteMass_totallyNonneg hβ 1 t (by simp) a.property z.property)
      (det_gammaDensity_nonneg hβ z y))
  convert h.mul_left (vandermonde y.val / vandermonde (dReal a)) using 1
  funext z
  rw [discreteAffineDensity, gammaLinkDensity]
  simp only [NNReal.coe_one, one_pow, inv_one, one_mul]
  field_simp [discrete_vandermonde_ne_zero z, discrete_vandermonde_ne_zero a]

private theorem gammaAffine_product_eq {n : ℕ} (β : ℝ) (t : ℝ≥0)
    (a : DChamber n) (y z : CChamber n) :
    gammaLinkDensity β a z * continuousDetDensity β 1 t z y =
      (vandermonde y.val / vandermonde (dReal a)) *
        ExactSolIPS.andreiefIntegrand (fun i => gammaDensity ((a.val i : ℝ) + β))
          (fun j w => affineGammaDensity β 1 t w (y.val j)) z.val := by
  by_cases hz : CollisionFree z
  · have hV := vandermonde_ne_zero hz
    have hTranspose : (Matrix.of fun i j : Fin n => affineGammaDensity β 1 t (z.val i) (y.val j)) =
        (Matrix.of fun i j : Fin n => affineGammaDensity β 1 t (z.val j) (y.val i)).transpose := rfl
    rw [gammaLinkDensity, continuousDetDensity, ExactSolIPS.andreiefIntegrand,
      hTranspose, Matrix.det_transpose]
    simp only [NNReal.coe_one, one_pow, inv_one, one_mul]
    field_simp [hV]
  · have hNI : ¬Function.Injective z.val := fun hi => hz (z.property.1.strictMono_of_injective hi)
    have hV : vandermonde z.val = 0 := Matrix.det_vandermonde_eq_zero_iff.mpr
      (Function.not_injective_iff.mp hNI)
    simp [gammaLinkDensity, hV,
      ExactSolIPS.andreiefIntegrand_eq_zero_of_not_injective _ _ _ hNI]

private theorem gammaAffine_integral {n : ℕ} (β : ℝ) (t : ℝ≥0)
    (a : DChamber n) (y : CChamber n)
    (hfg : ∀ i j : Fin n, IntegrableOn (fun w => gammaDensity ((a.val i : ℝ) + β) w *
      affineGammaDensity β 1 t w (y.val j)) (Ioi 0)) :
    Integrable (fun z => gammaLinkDensity β a z * continuousDetDensity β 1 t z y) (chamberVolume n) ∧
    (∫ z, gammaLinkDensity β a z * continuousDetDensity β 1 t z y ∂chamberVolume n) =
      (vandermonde y.val / vandermonde (dReal a)) *
        (Matrix.of fun i j : Fin n => ∫ w in Ioi (0 : ℝ),
          gammaDensity ((a.val i : ℝ) + β) w * affineGammaDensity β 1 t w (y.val j)).det := by
  obtain ⟨hi, he⟩ := chamber_andreief (fun i => gammaDensity ((a.val i : ℝ) + β))
    (fun j w => affineGammaDensity β 1 t w (y.val j)) hfg
  have hp : (fun z => gammaLinkDensity β a z * continuousDetDensity β 1 t z y) =
      fun z : CChamber n => (vandermonde y.val / vandermonde (dReal a)) *
        ExactSolIPS.andreiefIntegrand (fun i => gammaDensity ((a.val i : ℝ) + β))
          (fun j w => affineGammaDensity β 1 t w (y.val j)) z.val :=
    funext (gammaAffine_product_eq β t a y)
  rw [hp, integral_const_mul, he]
  exact ⟨hi.const_mul _, rfl⟩


private theorem gammaLinkDensity_zero_of_not_collisionFree {n : ℕ} (β : ℝ)
    (a : DChamber n) (z : CChamber n) (hz : ¬CollisionFree z) : gammaLinkDensity β a z = 0 := by
  have hNI : ¬Function.Injective z.val := fun hi => hz (z.property.1.strictMono_of_injective hi)
  have hV : vandermonde z.val = 0 := Matrix.det_vandermonde_eq_zero_iff.mpr
    (Function.not_injective_iff.mp hNI)
  simp [gammaLinkDensity, hV]

private theorem measurable_continuousDetDensity_uncurry {n : ℕ} (β : ℝ) (t : ℝ≥0) :
    Measurable (fun p : CChamber n × CChamber n => continuousDetDensity β 1 t p.1 p.2) := by
  have hV : Measurable (fun x : CChamber n => vandermonde x.val) := by
    apply Continuous.measurable
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => ((continuous_apply i).comp continuous_subtype_val).pow _
  have hdet : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hM : Measurable (fun p : CChamber n × CChamber n =>
      (fun i j : Fin n => affineGammaDensity β 1 t (p.1.val i) (p.2.val j))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hi : Measurable (fun p : CChamber n × CChamber n => p.1.val i) :=
      ((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_fst
    have hj : Measurable (fun p : CChamber n × CChamber n => p.2.val j) :=
      ((measurable_pi_apply j).comp measurable_subtype_coe).comp measurable_snd
    have hcoords := hi.prodMk hj
    have hcomp := (measurable_affineGammaDensity_uncurry β 1 t).comp hcoords
    simpa only [Function.comp_def] using hcomp

  simp only [continuousDetDensity, NNReal.coe_one, one_pow, inv_one, one_mul]
  exact ((hV.comp measurable_snd).div (hV.comp measurable_fst)).mul (hdet.measurable.comp hM)

private theorem gammaAffine_product_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) (a : DChamber n) (z y : CChamber n) :
    0 ≤ gammaLinkDensity β a z * continuousDetDensity β 1 t z y := by
  by_cases hz : CollisionFree z
  · exact mul_nonneg (gammaLinkDensity_nonneg hβ a z)
      (continuousDetDensity_nonneg hβ (by norm_num) ht z y hz)
  · rw [gammaLinkDensity_zero_of_not_collisionFree β a z hz, zero_mul]

private noncomputable def reverseDiscreteDensity {n : ℕ} (β : ℝ) (t : ℝ≥0)
    (a : DChamber n) (y : CChamber n) : ℝ :=
  ∑' z : DChamber n, discreteAffineDensity β 1 t a z * gammaLinkDensity β z y

private theorem discreteGamma_comp_density {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (t : ℝ≥0) (a : DChamber n) :
    (gammaLink n β ∘ₖ discreteAffine n β 1 t) a =
      (chamberVolume n).withDensity (fun y => ENNReal.ofReal (reverseDiscreteDensity β t a y)) := by
  have hseries (y : CChamber n) : ENNReal.ofReal (reverseDiscreteDensity β t a y) =
      ∑' z : DChamber n, ENNReal.ofReal (discreteAffineDensity β 1 t a z) *
        ENNReal.ofReal (gammaLinkDensity β z y) := by
    rw [reverseDiscreteDensity, ENNReal.ofReal_tsum_of_nonneg
      (fun z => mul_nonneg (discreteAffineDensity_nonneg hβ 1 t (by simp) a z)
        (gammaLinkDensity_nonneg hβ z y)) (hasSum_discreteGamma_comp hβ t a y).summable]
    exact tsum_congr (fun z => ENNReal.ofReal_mul (discreteAffineDensity_nonneg hβ 1 t (by simp) a z))
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs]
  change (∫⁻ z, (gammaLink n β z) s ∂(Measure.count.withDensity
    (fun z => ENNReal.ofReal (discreteAffineDensity β 1 t a z)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    ((gammaLink n β).measurable_coe hs), lintegral_count, withDensity_apply _ hs]
  simp_rw [hseries]
  rw [lintegral_tsum (fun z => ((measurable_gammaLinkDensity β z).ennreal_ofReal.const_mul _).aemeasurable)]
  apply tsum_congr
  intro z
  change ENNReal.ofReal (discreteAffineDensity β 1 t a z) *
    ((chamberVolume n).withDensity (fun y => ENNReal.ofReal (gammaLinkDensity β z y))) s = _
  rw [withDensity_apply _ hs, lintegral_const_mul _ (measurable_gammaLinkDensity β z).ennreal_ofReal]

private noncomputable def reverseContinuousDensity {n : ℕ} (β : ℝ) (t : ℝ≥0)
    (a : DChamber n) (y : CChamber n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (gammaLinkDensity β a z * continuousDetDensity β 1 t z y) ∂chamberVolume n

private theorem continuousGamma_comp_density {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) (a : DChamber n) :
    (continuousAffine n β 1 t ∘ₖ gammaLink n β) a =
      (chamberVolume n).withDensity (reverseContinuousDensity β t a) := by
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs]
  change (∫⁻ z, (continuousAffine n β 1 t z) s ∂((chamberVolume n).withDensity
    (fun z => ENNReal.ofReal (gammaLinkDensity β a z)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaLinkDensity β a).ennreal_ofReal
    ((continuousAffine n β 1 t).measurable_coe hs)]
  have hp (z : CChamber n) :
      ENNReal.ofReal (gammaLinkDensity β a z) * (continuousAffine n β 1 t z) s =
        ∫⁻ y in s, ENNReal.ofReal (gammaLinkDensity β a z * continuousDetDensity β 1 t z y) ∂chamberVolume n := by
    by_cases hz : CollisionFree z
    · rw [continuousAffine_hasContinuousDetDensity hβ (by norm_num) ht z hz, withDensity_apply _ hs]
      simp_rw [ENNReal.ofReal_mul (gammaLinkDensity_nonneg hβ a z)]
      have hmz : Measurable (fun y : CChamber n => continuousDetDensity β 1 t z y) :=
        Measurable.of_uncurry_left (f := continuousDetDensity β 1 t)
          (measurable_continuousDetDensity_uncurry β t)
      rw [lintegral_const_mul _ hmz.ennreal_ofReal]
    · simp [gammaLinkDensity_zero_of_not_collisionFree β a z hz]
  simp only [Pi.mul_apply]
  rw [lintegral_congr (fun z => hp z), withDensity_apply _ hs]
  have hm : Measurable (fun p : CChamber n × CChamber n =>
      ENNReal.ofReal (gammaLinkDensity β a p.1 * continuousDetDensity β 1 t p.1 p.2)) :=
    (((measurable_gammaLinkDensity β a).comp measurable_fst).mul
      (measurable_continuousDetDensity_uncurry β t)).ennreal_ofReal
  exact lintegral_lintegral_swap hm.aemeasurable


/-- Reverse scalar intertwining lifted by countable Cauchy–Binet and ordered Andréief. -/
theorem reverse_gateway_positiveTime (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) :
    gammaLink n β ∘ₖ discreteAffine n β 1 t = continuousAffine n β 1 t ∘ₖ gammaLink n β := by
  apply Kernel.ext
  intro a
  rw [discreteGamma_comp_density hβ t a, continuousGamma_comp_density hβ ht a]
  apply withDensity_congr_ae
  have hcoord (i : Fin n) : ∀ᵐ y ∂chamberVolume n, ∀ j : Fin n,
      ((∑' m, affineDiscreteMass β 1 t (a.val i) m * gammaDensity ((m : ℝ) + β) (y.val j)) =
        ∫ w in Ioi (0 : ℝ), gammaDensity ((a.val i : ℝ) + β) w * affineGammaDensity β 1 t w (y.val j)) ∧
      IntegrableOn (fun w => gammaDensity ((a.val i : ℝ) + β) w *
        affineGammaDensity β 1 t w (y.val j)) (Ioi 0) := by
    exact ae_chamber_coords (n := n) ((scalar_reverse_ae hβ ht (a.val i)).and
      (integrable_gamma_affine_product hβ ht (a.val i)).prod_left_ae)
  have hgood := ae_all_iff.mpr hcoord
  filter_upwards [hgood] with y hy
  obtain ⟨hi, he⟩ := gammaAffine_integral β t a y (fun i j => (hy i j).2)
  have hm : (Matrix.of fun i j : Fin n => ∑' m : ℕ,
      affineDiscreteMass β 1 t (a.val i) m * gammaDensity ((m : ℝ) + β) (y.val j)) =
      Matrix.of (fun i j : Fin n => ∫ w in Ioi (0 : ℝ),
        gammaDensity ((a.val i : ℝ) + β) w * affineGammaDensity β 1 t w (y.val j)) := by
    ext i j
    exact (hy i j).1
  rw [reverseContinuousDensity, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun z => gammaAffine_product_nonneg hβ ht a z y))]
  rw [reverseDiscreteDensity, (hasSum_discreteGamma_comp hβ t a y).tsum_eq, he, hm]

/-- The reverse identity (11), including time zero. -/
theorem reverse_gateway (n : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    gammaLink n β ∘ₖ nonstationaryD n β t = nonstationaryC n β t ∘ₖ gammaLink n β := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp [nonstationaryD, nonstationaryC]
  · simpa only [nonstationaryD, nonstationaryC, ite_eq_right ht.ne'] using
      reverse_gateway_positiveTime n hβ ht

end LeanGateway
