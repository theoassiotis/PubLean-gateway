import LeanGateway.WishartLaplaceUniqueness
import LeanGateway.DiscreteFellerBridge
import ISDE.Finite.MatrixSpectralSemigroup

namespace LeanGateway.WishartSpectrum

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ComplexOrder BigOperators NNReal ProbabilityTheory Topology ZeroAtInfty
noncomputable section
set_option backward.isDefEq.respectTransparency false

open WishartLaplaceUniqueness (PSDCone)

-- The pinned ISDE library uses Mathlib's product measurable structure on matrices;
-- the gateway cone separately retains its declared Borel measurable structure.
local instance positiveHermitianMeasurableSpace (n : ℕ) :
    MeasurableSpace (ISDE.Finite.PositiveHermitian n) := by
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.instMeasurableSpace
  exact inferInstance

local instance positiveHermitianBorelSpace (n : ℕ) : BorelSpace (ISDE.Finite.PositiveHermitian n) := by
  let : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.instMeasurableSpace
  infer_instance

/-- The two positive matrix carriers retain literally the same matrix entries. -/
def psdPositiveHermitianHomeomorph (n : ℕ) : PSDCone n ≃ₜ ISDE.Finite.PositiveHermitian n where
  toFun X := ⟨⟨X.val, X.property.isHermitian.isSelfAdjoint⟩, X.property⟩
  invFun H := ⟨H.val.val, H.property⟩
  left_inv X := rfl
  right_inv H := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] theorem psdPositiveHermitianHomeomorph_matrix {n : ℕ} (X : PSDCone n) :
    ((psdPositiveHermitianHomeomorph n X).val : Matrix (Fin n) (Fin n) ℂ) = X.val := rfl

@[simp] theorem psdPositiveHermitianHomeomorph_symm_matrix {n : ℕ}
    (H : ISDE.Finite.PositiveHermitian n) :
    ((psdPositiveHermitianHomeomorph n).symm H).val = H.val.val := rfl

/-- Reversal converts the gateway's increasing convention to the pinned ISDE decreasing chamber. -/
def chamberReverseHomeomorph (n : ℕ) : CChamber n ≃ₜ ISDE.WFin n where
  toFun x := ⟨fun i => x.val i.rev,
    ⟨fun i j hij => x.property.1 (Fin.rev_le_rev.mpr hij), fun i => x.property.2 i.rev⟩⟩
  invFun y := ⟨fun i => y.val i.rev,
    ⟨fun i j hij => y.property.1 (Fin.rev_le_rev.mpr hij), fun i => y.property.2 i.rev⟩⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv y := by apply Subtype.ext; funext i; simp
  continuous_toFun := (continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _

@[simp] theorem chamberReverseHomeomorph_apply {n : ℕ} (x : CChamber n) (i : Fin n) :
    (chamberReverseHomeomorph n x).val i = x.val i.rev := rfl

@[simp] theorem chamberReverseHomeomorph_symm_apply {n : ℕ} (y : ISDE.WFin n) (i : Fin n) :
    ((chamberReverseHomeomorph n).symm y).val i = y.val i.rev := rfl

/-- The actual ordered spectrum, transported to increasing nonnegative coordinates. -/
def spectrum {n : ℕ} (X : PSDCone n) : CChamber n :=
  (chamberReverseHomeomorph n).symm
    (ISDE.Finite.positiveHermitianEigenvalues (psdPositiveHermitianHomeomorph n X))

/-- A diagonal section compatible with the source's decreasing matrix convention. -/
def diagonalSection {n : ℕ} (x : CChamber n) : PSDCone n :=
  (psdPositiveHermitianHomeomorph n).symm
    (ISDE.Finite.positiveHermitianDiagonal (chamberReverseHomeomorph n x))

@[simp] theorem diagonalSection_matrix {n : ℕ} (x : CChamber n) :
    (diagonalSection x).val = Matrix.diagonal (fun i => (x.val i.rev : ℂ)) := rfl

@[simp] theorem spectrum_diagonalSection {n : ℕ} (x : CChamber n) :
    spectrum (diagonalSection x) = x := by
  simp [spectrum, diagonalSection]

theorem continuous_spectrum {n : ℕ} : Continuous (@spectrum n) :=
  (chamberReverseHomeomorph n).symm.continuous.comp
    (ISDE.Finite.continuous_positiveHermitianEigenvalues.comp (psdPositiveHermitianHomeomorph n).continuous)

theorem continuous_diagonalSection {n : ℕ} : Continuous (@diagonalSection n) :=
  (psdPositiveHermitianHomeomorph n).symm.continuous.comp
    (ISDE.Finite.continuous_positiveHermitianDiagonal.comp (chamberReverseHomeomorph n).continuous)

theorem isProperMap_spectrum {n : ℕ} : IsProperMap (@spectrum n) :=
  (chamberReverseHomeomorph n).symm.isProperMap.comp
    (ISDE.Finite.isProperMap_positiveHermitianEigenvalues.comp (psdPositiveHermitianHomeomorph n).isProperMap)

theorem isProperMap_diagonalSection {n : ℕ} : IsProperMap (@diagonalSection n) :=
  (psdPositiveHermitianHomeomorph n).symm.isProperMap.comp
    (ISDE.Finite.isProperMap_positiveHermitianDiagonal.comp (chamberReverseHomeomorph n).isProperMap)

/-- The literal deterministic spectral kernel on the actual positive semidefinite cone. -/
def spectrumKernel (n : ℕ) : Kernel (PSDCone n) (CChamber n) :=
  Kernel.deterministic spectrum continuous_spectrum.measurable

@[simp] theorem spectrumKernel_apply {n : ℕ} (X : PSDCone n) :
    spectrumKernel n X = Measure.dirac (spectrum X) := rfl

/-- Pull back a C₀ spectral test by the actual proper spectrum map. -/
def spectrumC0Pullback {n : ℕ} (f : C₀(CChamber n, ℝ)) : C₀(PSDCone n, ℝ) :=
  f.comp ⟨⟨spectrum, continuous_spectrum⟩,
    (isProperMap_iff_tendsto_cocompact.mp isProperMap_spectrum).2⟩

@[simp] theorem spectrumC0Pullback_apply {n : ℕ} (f : C₀(CChamber n, ℝ)) (X : PSDCone n) :
    spectrumC0Pullback f X = f (spectrum X) := rfl

/-- The literal deterministic spectral kernel is a Feller Markov link. -/
theorem spectrumKernel_isFellerMarkov (n : ℕ) : IsFellerMarkov (spectrumKernel n) := by
  refine ⟨inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),
    fun f => ⟨spectrumC0Pullback f, ?_⟩⟩
  intro X
  rw [spectrumC0Pullback_apply, spectrumKernel_apply, integral_dirac]

section Transport

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]

/-- Change state coordinates by an actual homeomorphism. -/
def transportKernel (e : E ≃ₜ F) (κ : Kernel E E) : Kernel F F :=
  (κ.comap e.symm e.symm.continuous.measurable).map e

@[simp] theorem transportKernel_apply (e : E ≃ₜ F) (κ : Kernel E E) (y : F) :
    transportKernel e κ y = (κ (e.symm y)).map e := by
  rw [transportKernel, Kernel.map_apply _ e.continuous.measurable, Kernel.comap_apply]

instance transportKernel_isMarkov (e : E ≃ₜ F) (κ : Kernel E E) [IsMarkovKernel κ] :
    IsMarkovKernel (transportKernel e κ) :=
  Kernel.IsMarkovKernel.map _ e.continuous.measurable

@[simp] theorem transportKernel_id (e : E ≃ₜ F) : transportKernel e Kernel.id = Kernel.id := by
  apply Kernel.ext
  intro y
  rw [transportKernel_apply, Kernel.id_apply, Kernel.id_apply,
    Measure.map_dirac' e.continuous.measurable, e.apply_symm_apply]

theorem transportKernel_comp (e : E ≃ₜ F) (κ η : Kernel E E) :
    transportKernel e (η ∘ₖ κ) = transportKernel e η ∘ₖ transportKernel e κ := by
  ext y A hA
  rw [transportKernel_apply, Measure.map_apply e.continuous.measurable hA,
    Kernel.comp_apply' _ _ _ (e.continuous.measurable hA),
    Kernel.comp_apply' _ _ _ hA, transportKernel_apply,
    lintegral_map ((transportKernel e η).measurable_coe hA) e.continuous.measurable]
  apply lintegral_congr
  intro z
  rw [transportKernel_apply, e.symm_apply_apply, Measure.map_apply e.continuous.measurable hA]

/-- Homeomorphic transport preserves the exact Markov semigroup laws. -/
def transportSemigroup (e : E ≃ₜ F) (Q : ISDE.MarkovSemigroup E) : ISDE.MarkovSemigroup F where
  kernel t := transportKernel e (Q.kernel t)
  markov t := by
    let := Q.markov t
    infer_instance
  zero := by rw [Q.zero, transportKernel_id]
  add s t := by rw [Q.add, transportKernel_comp]

/-- Homeomorphic transport preserves pointwise Feller continuity and the C₀ property. -/
theorem isFeller_transportSemigroup (e : E ≃ₜ F) (Q : ISDE.MarkovSemigroup E)
    (hQ : ISDE.IsFeller Q) : ISDE.IsFeller (transportSemigroup e Q) := by
  have hIntegral (f : C₀(F, ℝ)) (t : ℝ≥0) (y : F) :
      (∫ z, f z ∂(transportSemigroup e Q).kernel t y) =
        ∫ z, (f.comp e.toCocompactMap) z ∂Q.kernel t (e.symm y) := by
    rw [show (transportSemigroup e Q).kernel t = transportKernel e (Q.kernel t) from rfl,
      transportKernel_apply]
    exact integral_map e.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  constructor
  · intro t f
    obtain ⟨g, hg⟩ := hQ.1 t (f.comp e.toCocompactMap)
    refine ⟨g.comp e.symm.toCocompactMap, fun y => ?_⟩
    change g (e.symm y) = _
    rw [hg, hIntegral]
  · intro f y
    have ht := hQ.2 (f.comp e.toCocompactMap) (e.symm y)
    have he : (f.comp e.toCocompactMap) (e.symm y) = f y := by simp
    rw [he] at ht
    exact ht.congr' (Filter.Eventually.of_forall fun t => (hIntegral f t y).symm)

end Transport

/-- Unitary conjugation on the gateway cone, retaining the actual matrix action. -/
def conjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDCone n) : PSDCone n :=
  (psdPositiveHermitianHomeomorph n).symm
    (ISDE.Finite.positiveHermitianConjugate U (psdPositiveHermitianHomeomorph n X))

@[simp] theorem conjugate_matrix {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDCone n) :
    (conjugate U X).val = (U : Matrix (Fin n) (Fin n) ℂ) * X.val *
      (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose := by
  exact CauchyMoments.hermitianConjugate_coe U (psdPositiveHermitianHomeomorph n X).val

theorem continuous_conjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (conjugate U) :=
  (psdPositiveHermitianHomeomorph n).symm.continuous.comp
    ((ISDE.Finite.continuous_positiveHermitianConjugate U).comp
      (psdPositiveHermitianHomeomorph n).continuous)

@[simp] theorem spectrum_conjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDCone n) :
    spectrum (conjugate U X) = spectrum X := by
  simp [spectrum, conjugate]

/-- The equivariance hypothesis is literal pushforward by unitary conjugation. -/
def UnitaryEquivariant {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n)) : Prop :=
  ∀ t U X, Q.kernel t (conjugate U X) = (Q.kernel t X).map (conjugate U)

theorem transport_positiveHermitian_equivariant {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n))
    (hQ : UnitaryEquivariant Q) :
    ∀ t U H, (transportSemigroup (psdPositiveHermitianHomeomorph n) Q).kernel t
      (ISDE.Finite.positiveHermitianConjugate U H) =
      ((transportSemigroup (psdPositiveHermitianHomeomorph n) Q).kernel t H).map
        (ISDE.Finite.positiveHermitianConjugate U) := by
  intro t U H
  change transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t)
      (ISDE.Finite.positiveHermitianConjugate U H) =
    (transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t) H).map _
  rw [transportKernel_apply, transportKernel_apply]
  have he : (psdPositiveHermitianHomeomorph n).symm
      (ISDE.Finite.positiveHermitianConjugate U H) =
      conjugate U ((psdPositiveHermitianHomeomorph n).symm H) := by simp [conjugate]
  rw [he, hQ, Measure.map_map (psdPositiveHermitianHomeomorph n).continuous.measurable
    (continuous_conjugate U).measurable,
    Measure.map_map (ISDE.Finite.continuous_positiveHermitianConjugate U).measurable
      (psdPositiveHermitianHomeomorph n).continuous.measurable]
  congr 1

/-- Checked descent of a unitary-equivariant PSD matrix semigroup to our increasing chamber. -/
def spectralSemigroup {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n))
    (hQ : UnitaryEquivariant Q) : ISDE.MarkovSemigroup (CChamber n) :=
  transportSemigroup (chamberReverseHomeomorph n).symm
    (ISDE.Finite.spectralMatrixSemigroup
      (transportSemigroup (psdPositiveHermitianHomeomorph n) Q)
      (transport_positiveHermitian_equivariant Q hQ))

/-- The descended transition is precisely the matrix law from the diagonal followed by spectrum. -/
theorem spectralSemigroup_apply {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n))
    (hQ : UnitaryEquivariant Q) (t : ℝ≥0) (x : CChamber n) :
    (spectralSemigroup Q hQ).kernel t x = (Q.kernel t (diagonalSection x)).map spectrum := by
  change transportKernel (chamberReverseHomeomorph n).symm
    (ISDE.Finite.spectralMatrixKernel
      (transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t))) x = _
  rw [transportKernel_apply, ISDE.Finite.spectralMatrixKernel_apply, transportKernel_apply,
    Measure.map_map ISDE.Finite.continuous_positiveHermitianEigenvalues.measurable
      (psdPositiveHermitianHomeomorph n).continuous.measurable,
    Measure.map_map (chamberReverseHomeomorph n).symm.continuous.measurable
      (ISDE.Finite.continuous_positiveHermitianEigenvalues.comp
        (psdPositiveHermitianHomeomorph n).continuous).measurable]
  rfl

theorem isFeller_spectralSemigroup {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n))
    (hF : ISDE.IsFeller Q) (hQ : UnitaryEquivariant Q) :
    ISDE.IsFeller (spectralSemigroup Q hQ) :=
  isFeller_transportSemigroup _ _ (ISDE.Finite.isFeller_spectralMatrixSemigroup _
    (isFeller_transportSemigroup _ Q hF) (transport_positiveHermitian_equivariant Q hQ))

 
theorem isFellerMarkovSemigroup_spectralSemigroup {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n))
    (hF : ISDE.IsFeller Q) (hQ : UnitaryEquivariant Q) :
    IsFellerMarkovSemigroup (spectralSemigroup Q hQ).kernel := by
  let S := spectralSemigroup Q hQ
  have hS := isFeller_spectralSemigroup Q hF hQ
  let : LocallyCompactSpace (CChamber n) :=
    (isClosed_closedChamber n).locallyCompactSpace
  exact isFellerMarkovSemigroup_of_pointwise S.kernel S.zero S.add
    (fun t => ⟨S.markov t, hS.1 t⟩) hS.2

/-- Every matrix start gives the same spectral law as its ordered diagonal section. -/
theorem spectralSemigroup_apply_of_matrix {n : ℕ} (Q : ISDE.MarkovSemigroup (PSDCone n))
    (hQ : UnitaryEquivariant Q) (t : ℝ≥0) (X : PSDCone n) :
    (spectralSemigroup Q hQ).kernel t (spectrum X) = (Q.kernel t X).map spectrum := by
  change transportKernel (chamberReverseHomeomorph n).symm
    (ISDE.Finite.spectralMatrixKernel
      (transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t))) (spectrum X) = _
  rw [transportKernel_apply]
  have he : ((chamberReverseHomeomorph n).symm).symm (spectrum X) =
      ISDE.Finite.positiveHermitianEigenvalues (psdPositiveHermitianHomeomorph n X) := by
    simp [spectrum]
  have hEquiv : ∀ U H, transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t)
      (ISDE.Finite.positiveHermitianConjugate U H) =
      (transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t) H).map
        (ISDE.Finite.positiveHermitianConjugate U) := transport_positiveHermitian_equivariant Q hQ t
  have hLaw := ISDE.Finite.spectralMatrixKernel_apply_of_equivariant
    (transportKernel (psdPositiveHermitianHomeomorph n) (Q.kernel t)) hEquiv
    (psdPositiveHermitianHomeomorph n X)
  rw [he, hLaw, transportKernel_apply,
    (psdPositiveHermitianHomeomorph n).symm_apply_apply,
    Measure.map_map ISDE.Finite.continuous_positiveHermitianEigenvalues.measurable
      (psdPositiveHermitianHomeomorph n).continuous.measurable,
    Measure.map_map (chamberReverseHomeomorph n).symm.continuous.measurable
      (ISDE.Finite.continuous_positiveHermitianEigenvalues.comp
        (psdPositiveHermitianHomeomorph n).continuous).measurable]
  rfl

theorem spectrum_surjective {n : ℕ} : Function.Surjective (@spectrum n) :=
  fun x => ⟨diagonalSection x, spectrum_diagonalSection x⟩

end
end LeanGateway.WishartSpectrum
