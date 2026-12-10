import LeanGateway.WishartSpectrum
import LeanGateway.WishartSpectralAndreief
import LeanGateway.WishartOrbitalLaplace
import LeanGateway.WishartBoundary
import LeanGateway.WishartConjugation
import LeanGateway.WishartFeller
import LeanGateway.FellerTools
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

namespace LeanGateway.WishartSpectrumIdentification

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ComplexOrder BigOperators NNReal ProbabilityTheory Topology ZeroAtInfty
noncomputable section
set_option backward.isDefEq.respectTransparency false

open WishartLaplaceUniqueness (PSDCone)
open WishartSpectrum

local instance unitaryMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.instMeasurableSpace
  exact inferInstance

local instance unitaryBorelSpace (n : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  let : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.instMeasurableSpace
  infer_instance

local instance orbitalHermitianMeasurableSpace (n : ℕ) :
    MeasurableSpace (OV.MatrixModel.Hermitian n) := by
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.instMeasurableSpace
  exact inferInstance

local instance orbitalHermitianBorelSpace (n : ℕ) : BorelSpace (OV.MatrixModel.Hermitian n) := by
  let : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.instMeasurableSpace
  infer_instance

/-- Feller kernels agreeing at collision-free starts agree on every boundary face. -/
theorem kernel_eq_of_collisionFree {n : ℕ} {P R : Kernel (CChamber n) (CChamber n)}
    (hP : IsFellerMarkov P) (hR : IsFellerMarkov R)
    (hstrict : ∀ x : CChamber n, CollisionFree x → P x = R x) : P = R := by
  have := hP.1
  have := hR.1
  let : LocallyCompactSpace (CChamber n) := (isClosed_closedChamber n).locallyCompactSpace
  apply Kernel.ext
  intro x
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let f₀ : C₀(CChamber n, ℝ) := ⟨⟨f, f.continuous⟩, zero_at_infty f⟩
  obtain ⟨g, hg⟩ := hP.2 f₀
  obtain ⟨h, hh⟩ := hR.2 f₀
  have he : g x = h x := by
    apply (isClosed_eq g.continuous h.continuous).mem_of_tendsto (tendsto_positiveStrictApprox x)
    exact Filter.Eventually.of_forall fun k => by
      change g (positiveStrictApprox x k) = h (positiveStrictApprox x k)
      rw [hg, hh, hstrict _ (collisionFree_positiveStrictApprox x k)]
  rw [hg, hh] at he
  change (∫ y, f y ∂P x) = ∫ y, f y ∂R x at he
  exact he

private theorem continuous_jointConjugate {n : ℕ} :
    Continuous (fun p : PSDCone n × Matrix.unitaryGroup (Fin n) ℂ => conjugate p.2 p.1) := by
  have hU : Continuous (fun p : PSDCone n × Matrix.unitaryGroup (Fin n) ℂ =>
      (p.2 : Matrix (Fin n) (Fin n) ℂ)) := continuous_subtype_val.comp continuous_snd
  have hX : Continuous (fun p : PSDCone n × Matrix.unitaryGroup (Fin n) ℂ => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  apply Continuous.subtype_mk
  convert (hU.matrix_mul hX).matrix_mul hU.star using 1
  funext p
  exact conjugate_matrix p.2 p.1

/-- Actual Haar averaging of the literal unitary conjugation action on PSD matrices. -/
def haarConjugationKernel (n : ℕ) : Kernel (PSDCone n) (PSDCone n) :=
  ((Kernel.id : Kernel (PSDCone n) (PSDCone n)).prod
    (Kernel.const _ (OV.MatrixModel.unitaryHaar n))).map
      (fun p : PSDCone n × Matrix.unitaryGroup (Fin n) ℂ => conjugate p.2 p.1)

instance haarConjugationKernel_isMarkov (n : ℕ) : IsMarkovKernel (haarConjugationKernel n) :=
  Kernel.IsMarkovKernel.map _ continuous_jointConjugate.measurable

theorem haarConjugationKernel_apply {n : ℕ} (X : PSDCone n) :
    haarConjugationKernel n X = (OV.MatrixModel.unitaryHaar n).map (fun U => conjugate U X) := by
  rw [haarConjugationKernel, Kernel.map_apply _ continuous_jointConjugate.measurable,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map continuous_jointConjugate.measurable measurable_prodMk_left]
  rfl

/-- Haar conjugation preserves the actual spectrum, including collisions. -/
theorem haarConjugationKernel_spectrum {n : ℕ} (X : PSDCone n) :
    (haarConjugationKernel n X).map spectrum = Measure.dirac (spectrum X) := by
  have hm : Measurable (fun U : Matrix.unitaryGroup (Fin n) ℂ => conjugate U X) :=
    (continuous_jointConjugate.comp (continuous_const.prodMk continuous_id)).measurable
  rw [haarConjugationKernel_apply, Measure.map_map continuous_spectrum.measurable hm]
  have he : spectrum ∘ (fun U : Matrix.unitaryGroup (Fin n) ℂ => conjugate U X) =
      fun _ => spectrum X := by funext U; exact spectrum_conjugate U X
  rw [he]
  simp

/-- Actual Haar orbital lift from increasing spectra into PSD matrices. -/
def orbitalLift (n : ℕ) : Kernel (CChamber n) (PSDCone n) :=
  (haarConjugationKernel n).comap diagonalSection continuous_diagonalSection.measurable

instance orbitalLift_isMarkov (n : ℕ) : IsMarkovKernel (orbitalLift n) := inferInstanceAs
  (IsMarkovKernel ((haarConjugationKernel n).comap diagonalSection continuous_diagonalSection.measurable))

@[simp] theorem orbitalLift_apply {n : ℕ} (y : CChamber n) :
    orbitalLift n y = haarConjugationKernel n (diagonalSection y) := rfl

/-- Pushing the orbital lift back by the literal spectrum recovers the input measure. -/
theorem orbitalLift_spectrum {n : ℕ} (μ : Measure (CChamber n)) :
    (orbitalLift n ∘ₘ μ).map spectrum = μ := by
  rw [Measure.map_comp μ (orbitalLift n) continuous_spectrum.measurable]
  have he : (orbitalLift n).map spectrum = Kernel.id := by
    apply Kernel.ext
    intro y
    rw [Kernel.map_apply _ continuous_spectrum.measurable, orbitalLift_apply,
      haarConjugationKernel_spectrum, spectrum_diagonalSection, Kernel.id_apply]
  rw [he, Measure.id_comp]

/-- Full PSD Laplace equality of actual Haar orbital lifts determines the spectral laws. -/
theorem measure_eq_of_orbitalLift_laplace_eq {n : ℕ}
    (μ ν : Measure (CChamber n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hL : ∀ S : Matrix (Fin n) (Fin n) ℂ, S.PosSemidef →
      (∫ X, Real.exp (-(X.val * S).trace.re) ∂(orbitalLift n ∘ₘ μ)) =
        ∫ X, Real.exp (-(X.val * S).trace.re) ∂(orbitalLift n ∘ₘ ν)) : μ = ν := by
  have he := WishartLaplaceUniqueness.measure_eq_of_psd_laplace_eq
    (orbitalLift n ∘ₘ μ) (orbitalLift n ∘ₘ ν) hL
  have hs := congrArg (fun ρ => ρ.map spectrum) he
  simpa only [orbitalLift_spectrum] using hs

@[simp] theorem conjugate_one {n : ℕ} (X : PSDCone n) :
    conjugate (1 : Matrix.unitaryGroup (Fin n) ℂ) X = X := by
  apply Subtype.ext
  simp [conjugate_matrix]

theorem conjugate_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDCone n) :
    conjugate (U * V) X = conjugate U (conjugate V X) := by
  apply Subtype.ext
  simp only [conjugate_matrix, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem exists_conjugate_diagonalSection {n : ℕ} (X : PSDCone n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, conjugate U X = diagonalSection (spectrum X) := by
  obtain ⟨U, hU⟩ := ISDE.Finite.exists_positiveHermitianConjugate_diagonal
    (psdPositiveHermitianHomeomorph n X)
  refine ⟨U, ?_⟩
  apply (psdPositiveHermitianHomeomorph n).injective
  simpa only [conjugate, diagonalSection, WishartSpectrum.spectrum, Homeomorph.apply_symm_apply] using hU

/-- Haar averaging only depends on the actual matrix spectrum. -/
theorem haarConjugationKernel_eq_orbitalLift_spectrum {n : ℕ} (X : PSDCone n) :
    haarConjugationKernel n X = orbitalLift n (spectrum X) := by
  obtain ⟨U, hU⟩ := exists_conjugate_diagonalSection X
  rw [orbitalLift_apply, haarConjugationKernel_apply, haarConjugationKernel_apply, ← hU]
  have hm : Measurable (fun V : Matrix.unitaryGroup (Fin n) ℂ => conjugate V X) :=
    (continuous_jointConjugate.comp (continuous_const.prodMk continuous_id)).measurable
  have he : (fun V : Matrix.unitaryGroup (Fin n) ℂ => conjugate V (conjugate U X)) =
      (fun V => conjugate V X) ∘ (fun V => V * U) := by
    funext V
    exact (conjugate_mul V U X).symm
  rw [he, ← Measure.map_map hm (measurable_mul_const U), map_mul_right_eq_self]

/-- Orbitalizing a matrix law is exactly lifting its spectral marginal by actual Haar orbits. -/
theorem orbitalLift_map_spectrum {n : ℕ} (μ : Measure (PSDCone n)) :
    orbitalLift n ∘ₘ μ.map spectrum = haarConjugationKernel n ∘ₘ μ := by
  ext A hA
  rw [Measure.bind_apply hA (orbitalLift n).aemeasurable,
    lintegral_map ((orbitalLift n).measurable_coe hA) continuous_spectrum.measurable,
    Measure.bind_apply hA (haarConjugationKernel n).aemeasurable]
  apply lintegral_congr
  intro X
  rw [haarConjugationKernel_eq_orbitalLift_spectrum]

/-- The diagonal matrix Laplace test in finite real coordinates. -/
def diagonalLaplaceTest {n : ℕ} (s : Fin n → ℝ) (X : PSDCone n) : ℝ :=
  Real.exp (-(∑ i, s i * (X.val i i).re))

private theorem continuous_diagonalLaplaceTest {n : ℕ} (s : Fin n → ℝ) :
    Continuous (diagonalLaplaceTest s) := by
  unfold diagonalLaplaceTest
  apply Real.continuous_exp.comp
  apply Continuous.neg
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)))

/-- The proved HCIZ identity applied to the actual PSD Haar orbital lift. -/
theorem orbitalLift_diagonalLaplace_eq_hciz {n : ℕ} (hn : 0 < n)
    (y : CChamber n) (hy : CollisionFree y) (s : Fin n → ℝ) (hs : Function.Injective s) :
    (∫ X, diagonalLaplaceTest s X ∂orbitalLift n y) =
      WishartSpectralAndreief.hcizDeterminant y.val s := by
  change StrictMono y.val at hy
  have hh := WishartOrbitalLaplace.rowOrbitalLaplace_reverse_eq_hcizDeterminant_of_pos
    hn y.val s hy hs
  let b := WishartOrbitalLaplace.reverseRow y.val hy.monotone
  have hmOV : Measurable (fun U : OV.MatrixModel.UnitaryMatrix n =>
      OV.MatrixModel.conjugate U (OV.MatrixModel.diagonal (OrbitalBetaRandomEntire.toTuple b))) :=
    ((OV.MatrixModel.continuous_conjugate n).comp (continuous_id.prodMk continuous_const)).measurable
  have hgOV : Continuous (fun A : OV.MatrixModel.Hermitian n =>
      Real.exp (-(∑ i, s i * OrbitalBetaRandomEntire.FiniteMatrix.realDiagonal A i))) := by
    unfold OrbitalBetaRandomEntire.FiniteMatrix.realDiagonal
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)))
  unfold WishartOrbitalLaplace.rowOrbitalLaplace at hh
  change (∫ A : OV.MatrixModel.Hermitian n,
    Real.exp (-(∑ i, s i * OrbitalBetaRandomEntire.FiniteMatrix.realDiagonal A i))
    ∂OV.MatrixModel.matrixOrbitalKernel n (OrbitalBetaRandomEntire.toTuple b)) = _ at hh
  rw [OV.MatrixModel.matrixOrbitalKernel_apply,
    integral_map hmOV.aemeasurable hgOV.aestronglyMeasurable] at hh
  have hmPSD : Measurable (fun U : Matrix.unitaryGroup (Fin n) ℂ => conjugate U (diagonalSection y)) :=
    (continuous_jointConjugate.comp (continuous_const.prodMk continuous_id)).measurable
  rw [orbitalLift_apply, haarConjugationKernel_apply,
    integral_map hmPSD.aemeasurable (continuous_diagonalLaplaceTest s).aestronglyMeasurable]
  convert hh using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by
    simp only [diagonalLaplaceTest, conjugate_matrix, diagonalSection_matrix,
      OrbitalBetaRandomEntire.FiniteMatrix.realDiagonal, OV.MatrixModel.conjugate, OV.MatrixModel.diagonal,
      OrbitalBetaRandomEntire.toTuple, b, WishartOrbitalLaplace.reverseRow, Matrix.star_eq_conjTranspose]

/-- The determinant transition gives no mass to collision targets. -/
theorem ae_collisionFree_continuousAffine {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x : CChamber n) (hx : CollisionFree x) :
    ∀ᵐ y ∂continuousAffine n β u v x, CollisionFree y := by
  rw [continuousAffine_hasContinuousDetDensity hβ hu hv x hx]
  have hm : Measurable (continuousDetDensity β u v x) := by
    have heq := funext fun y => poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx
    rw [← heq]
    exact measurable_const.mul ((measurable_poissonGammaDensity β _).comp (continuous_dilate _).measurable)
  apply (ae_withDensity_iff (f := fun y => ENNReal.ofReal (continuousDetDensity β u v x y))
    (ENNReal.measurable_ofReal.comp hm)).mpr
  exact Filter.Eventually.of_forall fun y hy => by
    by_contra hcollision
    have hni : ¬Function.Injective y.val := fun hi => hcollision (y.property.1.strictMono_of_injective hi)
    have hz : vandermonde y.val = 0 :=
      Matrix.det_vandermonde_eq_zero_iff.mpr (Function.not_injective_iff.mp hni)
    apply hy
    simp [continuousDetDensity, hz]

private theorem integrable_diagonalLaplaceTest {n : ℕ} (μ : Measure (PSDCone n)) [IsFiniteMeasure μ]
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) : Integrable (diagonalLaplaceTest s) μ := by
  apply Integrable.of_bound (continuous_diagonalLaplaceTest s).measurable.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun X => by
    rw [diagonalLaplaceTest, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hs i)
      (Complex.nonneg_iff.mp (X.property.diag_nonneg (i := i))).1

/-- Integrating a diagonal Laplace test through the actual orbital lift. -/
theorem integral_orbitalLift_diagonalLaplaceTest {n : ℕ}
    (μ : Measure (CChamber n)) [IsProbabilityMeasure μ] (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∫ X, diagonalLaplaceTest s X ∂(orbitalLift n ∘ₘ μ)) =
      ∫ y, (∫ X, diagonalLaplaceTest s X ∂orbitalLift n y) ∂μ := by
  exact Kernel.integral_comp (κ := Kernel.const Unit μ) (η := orbitalLift n) (a := ())
    (integrable_diagonalLaplaceTest (orbitalLift n ∘ₘ μ) s hs)

private theorem mobiusRates_injective {n : ℕ} (v : ℝ) (hv : 0 ≤ v)
    (s : Fin n → ℝ) (hs : Function.Injective s) (hs0 : ∀ i, 0 ≤ s i) :
    Function.Injective (WishartSpectralAndreief.mobiusRates v s) := by
  intro i j hij
  apply hs
  have hi : 1 + v * s i ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv (hs0 i))).ne'
  have hj : 1 + v * s j ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv (hs0 j))).ne'
  have he := (div_eq_div_iff hi hj).mp hij
  linear_combination he

/-- The orbitalized candidate spectral kernel has the exact affine HCIZ transform. -/
theorem orbitalLift_continuousAffine_diagonalLaplace {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (x : CChamber n) (hx : CollisionFree x) (s : Fin n → ℝ)
    (hs : Function.Injective s) (hs0 : ∀ i, 0 ≤ s i) :
    (∫ X, diagonalLaplaceTest s X ∂(orbitalLift n ∘ₘ continuousAffine n β u v x)) =
      (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
        WishartSpectralAndreief.hcizDeterminant (fun i => (u : ℝ) * x.val i)
          (WishartSpectralAndreief.mobiusRates v s) := by
  have := (continuousAffine_isFellerMarkov n hβ hu hv).1
  rw [integral_orbitalLift_diagonalLaplaceTest _ s hs0]
  rw [integral_congr_ae ((ae_collisionFree_continuousAffine hβ hu hv x hx).mono
    (fun y hy => orbitalLift_diagonalLaplace_eq_hciz hn y hy s hs))]
  exact WishartSpectralAndreief.continuousAffine_hciz_integral_injectiveRates hβ hu hv x hx s hs hs0

/-- Haar averaging commutes with every genuinely unitary-equivariant matrix kernel. -/
theorem haarConjugationKernel_commute {n : ℕ} (K : Kernel (PSDCone n) (PSDCone n))
    [IsMarkovKernel K]
    (hK : ∀ U X, K (conjugate U X) = (K X).map (conjugate U)) :
    haarConjugationKernel n ∘ₖ K = K ∘ₖ haarConjugationKernel n := by
  ext X A hA
  have hmX : Measurable (fun U : Matrix.unitaryGroup (Fin n) ℂ => conjugate U X) :=
    (continuous_jointConjugate.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Kernel.comp_apply' _ _ _ hA, Kernel.comp_apply' _ _ _ hA,
    haarConjugationKernel_apply, lintegral_map (K.measurable_coe hA) hmX]
  have hpre := continuous_jointConjugate.measurable hA
  calc
    _ = ∫⁻ Y, (OV.MatrixModel.unitaryHaar n) ((fun U => conjugate U Y) ⁻¹' A) ∂K X := by
      apply lintegral_congr
      intro Y
      rw [haarConjugationKernel_apply, Measure.map_apply _ hA]
      exact (continuous_jointConjugate.comp (continuous_const.prodMk continuous_id)).measurable
    _ = ((K X).prod (OV.MatrixModel.unitaryHaar n))
        ((fun p : PSDCone n × Matrix.unitaryGroup (Fin n) ℂ => conjugate p.2 p.1) ⁻¹' A) :=
      (Measure.prod_apply hpre).symm
    _ = ∫⁻ U, (K X) ((conjugate U) ⁻¹' A) ∂OV.MatrixModel.unitaryHaar n :=
      Measure.prod_apply_symm hpre
    _ = _ := by
      apply lintegral_congr
      intro U
      rw [← Measure.map_apply (continuous_conjugate U).measurable hA, ← hK U X]

/-- The diagonal-coordinate and matrix-trace Laplace tests coincide literally. -/
theorem diagonalLaplaceTest_eq_trace {n : ℕ} (s : Fin n → ℝ) (X : PSDCone n) :
    diagonalLaplaceTest s X = Real.exp (-(X.val * WishartBoundary.realDiagonal s).trace.re) := by
  unfold diagonalLaplaceTest WishartBoundary.realDiagonal
  congr 2
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Actual orbitalization of a matrix affine transition has the expected diagonal transform. -/
theorem haarConjugation_affine_diagonalLaplace {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    (hK : WishartBoundary.HasAffineKernelLaplace (β + (n : ℝ) - 1) u v K)
    (x : CChamber n) (hx : CollisionFree x) (s : Fin n → ℝ)
    (hs : Function.Injective s) (hs0 : ∀ i, 0 ≤ s i) :
    (∫ Y, diagonalLaplaceTest s Y ∂(haarConjugationKernel n ∘ₘ K (diagonalSection x))) =
      (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
        WishartSpectralAndreief.hcizDeterminant (fun i => (u : ℝ) * x.val i)
          (WishartSpectralAndreief.mobiusRates v s) := by
  have hEq : ∀ U X, K (conjugate U X) = (K X).map (conjugate U) := fun U X =>
    WishartBoundary.affineKernel_equivariant (show (0 : ℝ) ≤ v from v.coe_nonneg) K hK U
      (conjugate U) (continuous_conjugate U).measurable (conjugate_matrix U) X
  have hc := congrArg (fun P : Kernel (PSDCone n) (PSDCone n) => P (diagonalSection x))
    (haarConjugationKernel_commute K hEq)
  change haarConjugationKernel n ∘ₘ K (diagonalSection x) = K ∘ₘ orbitalLift n x at hc
  rw [hc]
  have hi := integrable_diagonalLaplaceTest (K ∘ₘ orbitalLift n x) s hs0
  change (∫ Y, diagonalLaplaceTest s Y ∂((K ∘ₖ haarConjugationKernel n) (diagonalSection x))) = _
  rw [Kernel.integral_comp (κ := haarConjugationKernel n) (η := K)
    (a := diagonalSection x) hi]
  change (∫ X, (∫ Y, diagonalLaplaceTest s Y ∂K X) ∂orbitalLift n x) = _
  have hTest (X : PSDCone n) : (∫ Y, diagonalLaplaceTest s Y ∂K X) =
      (∏ j : Fin n, (1 + (v : ℝ) * s j) ^ (-(β + (n : ℝ) - 1))) *
        diagonalLaplaceTest (fun i => (u : ℝ) * WishartSpectralAndreief.mobiusRates v s i) X := by
    simp_rw [diagonalLaplaceTest_eq_trace]
    have hk := hK X _ (WishartBoundary.realDiagonal_posSemidef hs0)
    change (∫ Y, Real.exp (-(Y.val * WishartBoundary.realDiagonal s).trace.re) ∂K X) = _ at hk
    rw [hk, WishartAffine.laplace,
      WishartBoundary.prefactor_realDiagonal _ v.coe_nonneg s hs0,
      WishartBoundary.affineRiccati_realDiagonal (u : ℝ) v.coe_nonneg s hs0]
    rfl
  simp_rw [hTest]
  rw [integral_const_mul]
  congr 1
  rw [orbitalLift_diagonalLaplace_eq_hciz hn x hx _]
  · exact (WishartSpectralAndreief.hcizDeterminant_scale (u : ℝ) x.val
      (WishartSpectralAndreief.mobiusRates v s)).symm
  · intro i j hij
    apply mobiusRates_injective (v : ℝ) v.coe_nonneg s hs hs0
    exact mul_left_cancel₀ (show (u : ℝ) ≠ 0 from (show (0 : ℝ) < u from hu).ne') hij

/-- Actual Haar orbital laws are invariant under every fixed unitary conjugation. -/
theorem haarConjugationKernel_invariant {n : ℕ} (X : PSDCone n)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    (haarConjugationKernel n X).map (conjugate V) = haarConjugationKernel n X := by
  have hm : Measurable (fun U : Matrix.unitaryGroup (Fin n) ℂ => conjugate U X) :=
    (continuous_jointConjugate.comp (continuous_const.prodMk continuous_id)).measurable
  rw [haarConjugationKernel_apply, Measure.map_map (continuous_conjugate V).measurable hm]
  have he : (conjugate V) ∘ (fun U : Matrix.unitaryGroup (Fin n) ℂ => conjugate U X) =
      (fun U => conjugate U X) ∘ (fun U => V * U) := by
    funext U
    exact (conjugate_mul V U X).symm
  rw [he, ← Measure.map_map hm (measurable_const_mul V), map_mul_left_eq_self]

theorem orbitalLift_invariant {n : ℕ} (μ : Measure (CChamber n))
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (orbitalLift n ∘ₘ μ).map (conjugate U) = orbitalLift n ∘ₘ μ := by
  rw [Measure.map_comp μ (orbitalLift n) (continuous_conjugate U).measurable]
  congr 1
  funext y
  rw [Kernel.map_apply _ (continuous_conjugate U).measurable, orbitalLift_apply,
    haarConjugationKernel_invariant]

private theorem trace_pair_conjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (X S : Matrix (Fin n) (Fin n) ℂ) :
    (((U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose) *
      ((U : Matrix (Fin n) (Fin n) ℂ) * S * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose)).trace =
      (X * S).trace := by
  have hu : (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  calc
    _ = ((U : Matrix (Fin n) (Fin n) ℂ) * X *
        ((U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (U : Matrix (Fin n) (Fin n) ℂ)) * S *
          (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose).trace := by simp only [Matrix.mul_assoc]
    _ = ((U : Matrix (Fin n) (Fin n) ℂ) * (X * S) *
        (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose).trace := by rw [hu]; simp only [mul_one, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle, hu, one_mul]

/-- Unitary-invariant matrix laws may be tested at the actual diagonalized PSD test matrix. -/
theorem integral_trace_eq_diagonal_of_invariant {n : ℕ} (μ : Measure (PSDCone n))
    [IsProbabilityMeasure μ]
    (hinv : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, μ.map (conjugate U) = μ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    (∫ X, Real.exp (-(X.val * S).trace.re) ∂μ) =
      ∫ X, diagonalLaplaceTest (fun i => (spectrum (⟨S, hS⟩ : PSDCone n)).val i.rev) X ∂μ := by
  let r := spectrum (⟨S, hS⟩ : PSDCone n)
  obtain ⟨U, hU⟩ := exists_conjugate_diagonalSection (⟨S, hS⟩ : PSDCone n)
  have hmat : (U : Matrix (Fin n) (Fin n) ℂ) * S *
      (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose =
      WishartBoundary.realDiagonal (fun i => r.val i.rev) := by
    have hh := congrArg Subtype.val hU
    simpa only [conjugate_matrix, diagonalSection_matrix, WishartBoundary.realDiagonal, r] using hh
  have hd := WishartBoundary.realDiagonal_posSemidef (fun i => r.property.2 i.rev)
  have hm := integral_map (μ := μ) (continuous_conjugate U).measurable.aemeasurable
    (WishartBoundary.laplaceTest _ hd).continuous.measurable.aestronglyMeasurable
  rw [hinv U] at hm
  change (∫ X, Real.exp (-(X.val * WishartBoundary.realDiagonal (fun i => r.val i.rev)).trace.re) ∂μ) =
      ∫ X, Real.exp (-((conjugate U X).val * WishartBoundary.realDiagonal (fun i => r.val i.rev)).trace.re) ∂μ at hm
  calc
    _ = ∫ X, Real.exp (-((conjugate U X).val * WishartBoundary.realDiagonal
          (fun i => r.val i.rev)).trace.re) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun X => by
        dsimp only
        rw [conjugate_matrix, ← hmat, trace_pair_conjugate]
    _ = ∫ X, Real.exp (-(X.val * WishartBoundary.realDiagonal (fun i => r.val i.rev)).trace.re) ∂μ := hm.symm
    _ = _ := by
      simp_rw [diagonalLaplaceTest_eq_trace]
      rfl

private theorem norm_diagonalLaplaceTest_le_one {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (X : PSDCone n) : ‖diagonalLaplaceTest s X‖ ≤ 1 := by
  rw [diagonalLaplaceTest, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i hi => mul_nonneg (hs i)
    (Complex.nonneg_iff.mp (X.property.diag_nonneg (i := i))).1)

/-- The bounded diagonal Laplace integrals are continuous along nonnegative rate sequences. -/
theorem tendsto_integral_diagonalLaplaceTest {n : ℕ} (μ : Measure (PSDCone n)) [IsFiniteMeasure μ]
    (a : ℕ → Fin n → ℝ) (s : Fin n → ℝ) (ha0 : ∀ k i, 0 ≤ a k i)
    (ha : Tendsto a atTop (𝓝 s)) :
    Tendsto (fun k => ∫ X, diagonalLaplaceTest (a k) X ∂μ) atTop
      (𝓝 (∫ X, diagonalLaplaceTest s X ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Filter.Eventually.of_forall fun k => (continuous_diagonalLaplaceTest (a k)).measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall
      (norm_diagonalLaplaceTest_le_one (a k) (ha0 k))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun X => by
      unfold diagonalLaplaceTest
      apply Real.continuous_exp.continuousAt.tendsto.comp
      apply Tendsto.neg
      apply tendsto_finsetSum
      intro i hi
      exact (tendsto_pi_nhds.mp ha i).mul_const _

/-- Injective nonnegative diagonal rates already determine actual Haar orbital lifts. -/
theorem measure_eq_of_orbitalLift_diagonalLaplace_eq {n : ℕ}
    (μ ν : Measure (CChamber n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdiag : ∀ s : Fin n → ℝ, Function.Injective s → (∀ i, 0 ≤ s i) →
      (∫ X, diagonalLaplaceTest s X ∂(orbitalLift n ∘ₘ μ)) =
        ∫ X, diagonalLaplaceTest s X ∂(orbitalLift n ∘ₘ ν)) : μ = ν := by
  apply measure_eq_of_orbitalLift_laplace_eq μ ν
  intro S hS
  rw [integral_trace_eq_diagonal_of_invariant _ (orbitalLift_invariant μ) S hS,
    integral_trace_eq_diagonal_of_invariant _ (orbitalLift_invariant ν) S hS]
  let r := spectrum (⟨S, hS⟩ : PSDCone n)
  let a (k : ℕ) (i : Fin n) := (positiveStrictApprox r k).val i.rev
  have ha0 (k : ℕ) (i : Fin n) : 0 ≤ a k i := (positiveStrictApprox r k).property.2 i.rev
  have haI (k : ℕ) : Function.Injective (a k) :=
    (collisionFree_positiveStrictApprox r k).injective.comp Fin.rev_injective
  have ha : Tendsto a atTop (𝓝 (fun i => r.val i.rev)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((continuous_apply i.rev).comp continuous_subtype_val).continuousAt.tendsto.comp
      (tendsto_positiveStrictApprox r)
  have hμ := tendsto_integral_diagonalLaplaceTest (orbitalLift n ∘ₘ μ) a _ ha0 ha
  have hν := tendsto_integral_diagonalLaplaceTest (orbitalLift n ∘ₘ ν) a _ ha0 ha
  exact tendsto_nhds_unique hμ (hν.congr fun k => (hdiag (a k) (haI k) (ha0 k)).symm)

/-- Exact fixed-time spectral identification at collision-free starting points. -/
theorem spectrum_affineKernel_of_collisionFree {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    (hK : WishartBoundary.HasAffineKernelLaplace (β + (n : ℝ) - 1) u v K)
    (x : CChamber n) (hx : CollisionFree x) :
    (K (diagonalSection x)).map spectrum = continuousAffine n β u v x := by
  have hμ : IsProbabilityMeasure ((K (diagonalSection x)).map spectrum) :=
    (Measure.isProbabilityMeasure_map_iff continuous_spectrum.measurable.aemeasurable).mpr inferInstance
  have := (continuousAffine_isFellerMarkov n hβ hu hv).1
  apply measure_eq_of_orbitalLift_diagonalLaplace_eq
  intro s hs hs0
  rw [orbitalLift_map_spectrum,
    haarConjugation_affine_diagonalLaplace hn hβ hu hv K hK x hx s hs hs0,
    orbitalLift_continuousAffine_diagonalLaplace hn hβ hu hv x hx s hs hs0]

/-- The literal fixed-time diagonal-start matrix spectrum kernel. -/
def spectralKernel {n : ℕ} (K : Kernel (PSDCone n) (PSDCone n)) :
    Kernel (CChamber n) (CChamber n) :=
  (K.comap diagonalSection continuous_diagonalSection.measurable).map spectrum

@[simp] theorem spectralKernel_apply {n : ℕ} (K : Kernel (PSDCone n) (PSDCone n)) (x : CChamber n) :
    spectralKernel K x = (K (diagonalSection x)).map spectrum := by
  rw [spectralKernel, Kernel.map_apply _ continuous_spectrum.measurable, Kernel.comap_apply]

/-- Proper spectrum and diagonal-section maps transfer the fixed-time Feller property. -/
theorem spectralKernel_isFellerMarkov {n : ℕ} {K : Kernel (PSDCone n) (PSDCone n)}
    (hK : IsFellerMarkov K) : IsFellerMarkov (spectralKernel K) := by
  have := hK.1
  refine ⟨Kernel.IsMarkovKernel.map _ continuous_spectrum.measurable, fun f => ?_⟩
  obtain ⟨g, hg⟩ := hK.2 (spectrumC0Pullback f)
  let d : CocompactMap (CChamber n) (PSDCone n) :=
    ⟨⟨diagonalSection, continuous_diagonalSection⟩,
      (isProperMap_iff_tendsto_cocompact.mp isProperMap_diagonalSection).2⟩
  refine ⟨g.comp d, fun x => ?_⟩
  change g (diagonalSection x) = _
  rw [hg, spectralKernel_apply,
    integral_map (f := fun y : CChamber n => f y) continuous_spectrum.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  rfl

 

theorem spectralKernel_eq_continuousAffine {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    (hK : WishartBoundary.HasAffineKernelLaplace (β + (n : ℝ) - 1) u v K) :
    spectralKernel K = continuousAffine n β u v := by
  apply kernel_eq_of_collisionFree
    (spectralKernel_isFellerMarkov (WishartFeller.isFellerMarkov_of_hasAffineKernelLaplace K
      (show (0 : ℝ) < u from hu) v.coe_nonneg hK))
    (continuousAffine_isFellerMarkov n hβ hu hv)
  intro x hx
  rw [spectralKernel_apply]
  exact spectrum_affineKernel_of_collisionFree hn hβ hu hv K hK x hx

/-- Explicit pushforward form of the matrix spectrum identification. -/
theorem spectrum_affineKernel {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    (hK : WishartBoundary.HasAffineKernelLaplace (β + (n : ℝ) - 1) u v K)
    (x : CChamber n) :
    (K (diagonalSection x)).map spectrum = continuousAffine n β u v x := by
  rw [← spectralKernel_apply, spectralKernel_eq_continuousAffine hn hβ hu hv K hK]

/-- The same identification from every actual PSD matrix start, with its literal spectrum. -/
theorem spectrum_affineKernel_arbitraryStart {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (K : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel K]
    (hK : WishartBoundary.HasAffineKernelLaplace (β + (n : ℝ) - 1) u v K)
    (X : PSDCone n) :
    (K X).map spectrum = continuousAffine n β u v (spectrum X) := by
  obtain ⟨U, hU⟩ := exists_conjugate_diagonalSection X
  have hEq := WishartBoundary.affineKernel_equivariant v.coe_nonneg K hK U
    (conjugate U) (continuous_conjugate U).measurable (conjugate_matrix U) X
  have hm : Measurable (spectrum : PSDCone n → CChamber n) := continuous_spectrum.measurable
  calc
    _ = ((K X).map (conjugate U)).map spectrum := by
      rw [Measure.map_map hm (continuous_conjugate U).measurable]
      congr 1
      funext Y
      exact (spectrum_conjugate U Y).symm
    _ = (K (diagonalSection (spectrum X))).map spectrum := by rw [← hEq, hU]
    _ = _ := spectrum_affineKernel hn hβ hu hv K hK (spectrum X)

end
end LeanGateway.WishartSpectrumIdentification
