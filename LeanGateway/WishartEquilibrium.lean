import LeanGateway.WishartIdentificationResults
import LeanGateway.EnsembleNormalization
import LeanGateway.GatewayTimeOne

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory

namespace LeanGateway.WishartSpectrum

open WishartAffine WishartBoundary WishartLaplaceUniqueness

noncomputable section

/-- The all-zero PSD start. -/
def zeroPSD (n : ℕ) : PSDCone n := ⟨0, Matrix.PosSemidef.zero⟩

private def zeroChamber (n : ℕ) : CChamber n := ⟨0, monotone_const, fun _ => le_rfl⟩

private theorem spectrum_zeroPSD (n : ℕ) : spectrum (zeroPSD n) = zeroChamber n := by
  have he : diagonalSection (zeroChamber n) = zeroPSD n := by
    apply Subtype.ext
    simp only [diagonalSection_matrix, zeroPSD, zeroChamber, Pi.zero_apply, Complex.ofReal_zero]
    exact Matrix.diagonal_zero
  rw [← he, spectrum_diagonalSection]

private theorem siteDegree_eq_zero_iff_staircase {n : ℕ} (y : DChamber n) :
    siteDegree y = 0 ↔ y = ensembleStaircase n := by
  have hsum : (∑ i : Fin n, i.val) = degree n := by
    rw [degree_eq, ← Finset.sum_range_id]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
  constructor
  · intro hy
    have ht := siteDegree_add_degree y
    rw [hy, zero_add, ← hsum] at ht
    apply Subtype.ext
    funext i
    change y.val i = i.val
    by_contra hi
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => site_index_le y j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (site_index_le y i) (fun he => hi he.symm)⟩
    exact (ne_of_lt hlt) ht
  · rintro rfl
    change (∑ i : Fin n, i.val) - degree n = 0
    simp [hsum]

private theorem poissonLink_zeroChamber (n : ℕ) :
    poissonLink n (zeroChamber n) = Measure.dirac (ensembleStaircase n) := by
  classical
  have hZero (y : DChamber n) (hy : y ≠ ensembleStaircase n) :
      poissonLinkMass (zeroChamber n) y = 0 := by
    have hd : siteDegree y ≠ 0 := fun hd => hy ((siteDegree_eq_zero_iff_staircase y).mp hd)
    have h := poissonLinkMass_le_total (zeroChamber n) y
    simp only [zeroChamber, Pi.zero_apply, Finset.sum_const_zero, poissonMass, neg_zero,
      Real.exp_zero, zero_pow hd, mul_zero, zero_div] at h
    exact le_antisymm h (poissonLinkMass_nonneg _ _)
  have hOne : poissonLinkMass (zeroChamber n) (ensembleStaircase n) = 1 := by
    have h := (hasSum_poissonLinkMass (zeroChamber n)).tsum_eq
    have he : (fun y : DChamber n => poissonLinkMass (zeroChamber n) y) =
        fun y => if y = ensembleStaircase n then poissonLinkMass (zeroChamber n) (ensembleStaircase n) else 0 := by
      funext y
      split_ifs with hy
      · rw [hy]
      · exact hZero y hy
    rwa [he, tsum_ite_eq] at h
  apply Measure.ext_of_singleton
  intro y
  rw [poissonLink_singleton, Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hy : y = ensembleStaircase n
  · subst y
    simp [hOne]
  · simp [hZero _ hy, Pi.single_eq_of_ne (show ensembleStaircase n ≠ y from fun h => hy h.symm)]

private theorem laguerre_eq_gammaLink_staircase (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    laguerre n β = gammaLink n β (ensembleStaircase n) := by
  have hpos : ENNReal.ofReal (laguerreNormalizer n β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (laguerreNormalizer_pos n hβ)).ne'
  rw [laguerre, normalize, laguerreUnnormalized_mass n hβ,
    laguerreUnnormalized_eq_smul_gammaLink n hβ, smul_smul,
    ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_smul]

private theorem nonstationaryC_one_zeroChamber (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    nonstationaryC n β 1 (zeroChamber n) = laguerre n β := by
  rw [← remark16_forward, laguerre_eq_gammaLink_staircase n hβ]
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, poissonLink_zeroChamber, lintegral_dirac' _
    ((gammaLink n β).measurable_coe hs)]

/-- The central complex Wishart law with unit scale. -/
def centralWishart {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) : Measure (PSDCone n) :=
  criticalMatrixKernel hn hβ 1 (zeroPSD n)

instance centralWishart_isProbability {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (centralWishart hn hβ) := inferInstanceAs (IsProbabilityMeasure
      (criticalMatrixKernel hn hβ 1 (zeroPSD n)))

/-- The central law has determinant Laplace transform of shape `β+n−1`. -/
theorem centralWishart_laplace {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    (∫ Y, laplaceTest S hS Y ∂centralWishart hn hβ) = prefactor (shape β n) 1 S := by
  rw [centralWishart, criticalMatrixKernel_has_laplace hn hβ 1 (zeroPSD n) S hS]
  simp [laplace, zeroPSD]

theorem centralWishart_unitary {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (centralWishart hn hβ).map (conjugate U) = centralWishart hn hβ := by
  have hZero : conjugate U (zeroPSD n) = zeroPSD n := by
    apply Subtype.ext
    simp [zeroPSD]
  have h := criticalMatrixSemigroup_unitary hn hβ 1 U (zeroPSD n)
  rw [hZero] at h
  exact h.symm

/-- The stationary matrix semigroup preserves the central complex Wishart law. -/
theorem centralWishart_isInvariant {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    IsInvariant (stationaryMatrixKernel hn hβ) (centralWishart hn hβ) := by
  intro t
  change (stationaryMatrixKernel hn hβ t ∘ₖ criticalMatrixKernel hn hβ 1) (zeroPSD n) =
    criticalMatrixKernel hn hβ 1 (zeroPSD n)
  apply measure_eq_of_psd_laplace_eq
  intro S hS
  have hm := affineKernel_comp_laplace (NNReal.coe_nonneg (decay t))
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ≥0)) (NNReal.coe_nonneg (1 - decay t))
    (criticalMatrixKernel_has_laplace hn hβ 1) (stationaryMatrixKernel_has_laplace hn hβ t)
  have hsum : (1 : ℝ) * (decay t : ℝ) + ((1 - decay t : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_sub (decay_le_one t), NNReal.coe_one]
    ring
  have hL := hm (zeroPSD n) S hS
  have hR := criticalMatrixKernel_has_laplace hn hβ 1 (zeroPSD n) S hS
  change (∫ Y, laplaceTest S hS Y ∂(stationaryMatrixKernel hn hβ t ∘ₖ criticalMatrixKernel hn hβ 1) (zeroPSD n)) =
    ∫ Y, laplaceTest S hS Y ∂criticalMatrixKernel hn hβ 1 (zeroPSD n)
  rw [hL, hR]
  simp only [NNReal.coe_one, hsum, laplace, zeroPSD, zero_mul]

/-- The ordered spectral law of the central complex Wishart matrix is the Laguerre ensemble. -/
theorem centralWishart_map_spectrum {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    (centralWishart hn hβ).map spectrum = laguerre n β := by
  rw [centralWishart, criticalMatrixKernel_map_spectrum hn hβ, spectrum_zeroPSD]
  exact nonstationaryC_one_zeroChamber n hβ

end

end LeanGateway.WishartSpectrum
