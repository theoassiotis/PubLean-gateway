import LeanGateway.WishartSemigroup

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexOrder ProbabilityTheory

namespace LeanGateway.WishartSpectrum

open WishartAffine WishartBoundary WishartLaplaceUniqueness

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem exists_conjugate_diagonalSection (X : PSDCone n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      conjugate U X = diagonalSection (spectrum X) := by
  obtain ⟨U, hU⟩ := ISDE.Finite.exists_positiveHermitianConjugate_diagonal
    (psdPositiveHermitianHomeomorph n X)
  refine ⟨U, ?_⟩
  apply (psdPositiveHermitianHomeomorph n).injective
  simpa only [conjugate, diagonalSection, spectrum, Homeomorph.apply_symm_apply] using hU

theorem psdDilation_conjugate (u : ℝ≥0) (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDCone n) :
    conjugate U (psdDilation u X) = psdDilation u (conjugate U X) := by
  apply Subtype.ext
  simp only [conjugate_matrix, psdDilation, mul_smul_comm, smul_mul_assoc]

theorem psdDilation_diagonalSection (u : ℝ≥0) (x : CChamber n) :
    psdDilation u (diagonalSection x) = diagonalSection (dilate u x) := by
  apply Subtype.ext
  rw [show (psdDilation u (diagonalSection x)).val = (u : ℝ) • (diagonalSection x).val from rfl,
    diagonalSection_matrix, diagonalSection_matrix]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.smul_apply, dilate, Complex.real_smul]
  · simp [Matrix.smul_apply, hij, dilate]

/-- The actual ordered spectral map commutes with every nonnegative matrix dilation. -/
@[simp] theorem spectrum_psdDilation (u : ℝ≥0) (X : PSDCone n) :
    spectrum (psdDilation u X) = dilate u (spectrum X) := by
  obtain ⟨U, hU⟩ := exists_conjugate_diagonalSection X
  calc
    _ = spectrum (conjugate U (psdDilation u X)) := (spectrum_conjugate _ _).symm
    _ = spectrum (psdDilation u (diagonalSection (spectrum X))) := by
      rw [psdDilation_conjugate, hU]
    _ = _ := by rw [psdDilation_diagonalSection, spectrum_diagonalSection]

/-- The stationary spectral transition is the actual dilation of the critical
matrix spectral transition at the stationary clock. -/
theorem stationarySpectralSemigroup_kernel_eq_dilation {β : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (t : ℝ≥0) :
    (stationarySpectralSemigroup hn hβ).kernel t =
      dilationKernel n (decay t) ∘ₖ
        (criticalSpectralSemigroup hn hβ).kernel (stationaryClock t) := by
  apply Kernel.ext
  intro x
  change (spectralSemigroup (stationaryMatrixSemigroup hn hβ)
    (stationaryMatrixSemigroup_unitary hn hβ)).kernel t x = _
  rw [spectralSemigroup_apply]
  change (stationaryMatrixKernel hn hβ t (diagonalSection x)).map spectrum = _
  rw [stationaryMatrixKernel, psdDilationKernel, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (continuous_psdDilation (decay t)).measurable]
  rw [dilationKernel, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (continuous_dilate (decay t)).measurable]
  rw [criticalSpectralSemigroup, spectralSemigroup_apply]
  change ((criticalMatrixKernel hn hβ (stationaryClock t) (diagonalSection x)).map
    (psdDilation (decay t))).map spectrum =
      ((criticalMatrixKernel hn hβ (stationaryClock t) (diagonalSection x)).map spectrum).map
        (dilate (decay t))
  rw [Measure.map_map continuous_spectrum.measurable (continuous_psdDilation _).measurable,
    Measure.map_map (continuous_dilate _).measurable continuous_spectrum.measurable]
  congr 1
  funext X
  exact spectrum_psdDilation _ X

end

end LeanGateway.WishartSpectrum
