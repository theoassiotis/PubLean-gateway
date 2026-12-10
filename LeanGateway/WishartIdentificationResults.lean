import LeanGateway.WishartSpectralDilation
import LeanGateway.WishartSpectrumIdentification
import LeanGateway.ContinuousSemigroup
import LeanGateway.ChamberSupport

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace LeanGateway.WishartSpectrum

open WishartAffine WishartBoundary WishartLaplaceUniqueness WishartSpectrumIdentification

variable {n : ℕ} {β : ℝ}

/-- The ordered eigenvalue semigroup of the critical Wishart matrix law is the
closed-chamber Laguerre kernel from the gateway. -/
theorem criticalSpectralKernel_eq_nonstationaryC (hn : 0 < n) (hβ : 0 < β) :
    (criticalSpectralSemigroup hn hβ).kernel = nonstationaryC n β := by
  funext t
  rcases eq_zero_or_pos t with rfl | ht
  · rw [(criticalSpectralSemigroup hn hβ).zero, nonstationaryC_zero]
  · apply Kernel.ext
    intro x
    change (spectralSemigroup (criticalMatrixSemigroup hn hβ)
      (criticalMatrixSemigroup_unitary hn hβ)).kernel t x = _
    rw [spectralSemigroup_apply]
    change ((criticalMatrixKernel hn hβ t) (diagonalSection x)).map spectrum = nonstationaryC n β t x
    rw [nonstationaryC, ite_eq_right ht.ne']
    exact spectrum_affineKernel hn hβ (u := 1) (by norm_num) ht
      (criticalMatrixKernel hn hβ t) (criticalMatrixKernel_has_laplace hn hβ t) x

/-- The stationary ordered spectrum follows by the paper's time change and spatial dilation. -/
theorem stationarySpectralKernel_eq_stationaryC (hn : 0 < n) (hβ : 0 < β) :
    (stationarySpectralSemigroup hn hβ).kernel = stationaryC n β := by
  funext t
  rw [stationarySpectralSemigroup_kernel_eq_dilation, criticalSpectralKernel_eq_nonstationaryC,
    stationaryC_eq_dilation_nonstationaryC]

/-- Taking ordered eigenvalues after the critical matrix transition gives the
particle transition started from the matrix's ordered eigenvalues. -/
theorem criticalMatrixKernel_map_spectrum (hn : 0 < n) (hβ : 0 < β) (t : ℝ≥0) (X : PSDCone n) :
    (criticalMatrixKernel hn hβ t X).map spectrum = nonstationaryC n β t (spectrum X) := by
  change ((criticalMatrixSemigroup hn hβ).kernel t X).map spectrum = _
  rw [← spectralSemigroup_apply_of_matrix _ (criticalMatrixSemigroup_unitary hn hβ)]
  change (criticalSpectralSemigroup hn hβ).kernel t (spectrum X) = _
  rw [criticalSpectralKernel_eq_nonstationaryC hn hβ]

/-- The same matrix-to-eigenvalue transition identity for the stationary law. -/
theorem stationaryMatrixKernel_map_spectrum (hn : 0 < n) (hβ : 0 < β) (t : ℝ≥0) (X : PSDCone n) :
    (stationaryMatrixKernel hn hβ t X).map spectrum = stationaryC n β t (spectrum X) := by
  change ((stationaryMatrixSemigroup hn hβ).kernel t X).map spectrum = _
  rw [← spectralSemigroup_apply_of_matrix _ (stationaryMatrixSemigroup_unitary hn hβ)]
  change (stationarySpectralSemigroup hn hβ).kernel t (spectrum X) = _
  rw [stationarySpectralKernel_eq_stationaryC hn hβ]

/-- The critical transition gives a strictly positive simple spectrum at every positive time. -/
theorem criticalMatrixKernel_ae_interiorSpectrum (hn : 0 < n) (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) (X : PSDCone n) :
    ∀ᵐ Y ∂criticalMatrixKernel hn hβ t X, InteriorChamber (spectrum Y) := by
  apply (ae_map_iff continuous_spectrum.measurable.aemeasurable (measurableSet_interiorChamber n)).mp
  rw [criticalMatrixKernel_map_spectrum hn hβ, nonstationaryC, ite_eq_right ht.ne']
  exact continuousAffine_ae_interior β 1 ht (spectrum X)

/-- The stationary transition also gives a strictly positive simple spectrum at positive times. -/
theorem stationaryMatrixKernel_ae_interiorSpectrum (hn : 0 < n) (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) (X : PSDCone n) :
    ∀ᵐ Y ∂stationaryMatrixKernel hn hβ t X, InteriorChamber (spectrum Y) := by
  apply (ae_map_iff continuous_spectrum.measurable.aemeasurable (measurableSet_interiorChamber n)).mp
  rw [stationaryMatrixKernel_map_spectrum hn hβ, stationaryC, ite_eq_right ht.ne']
  exact continuousAffine_ae_interior β (decay t) (tsub_pos_of_lt (decay_lt_one ht)) (spectrum X)

end LeanGateway.WishartSpectrum
