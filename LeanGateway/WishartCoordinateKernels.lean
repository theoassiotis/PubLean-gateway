module

public import LeanGateway.WishartBoundary
public import LeanGateway.WishartCovarianceCompose

@[expose] public section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal Topology

namespace LeanGateway.WishartBoundary

open WishartAffine WishartLaplaceUniqueness

noncomputable section

variable {n : ℕ}

theorem continuous_covarianceLaplace_in_start (a : ℝ) (Q S : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun X : PSDCone n => covarianceLaplace a Q X.val S) := by
  unfold covarianceLaplace
  fun_prop

theorem laplaceTest_scalar (s : ℝ) (hS : (s • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef)
    (Y : PSDCone n) : laplaceTest (s • 1) hS Y = Real.exp (-s * traceReal Y) := by
  change Real.exp (-(Y.val * (s • 1)).trace.re) = _
  simp only [mul_smul_comm, mul_one, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, traceReal, neg_mul]

private def coordinateTraceLower (a t M s : ℝ) : ℝ :=
  (1 + t * s) ^ (-a) * Real.exp (-(s * M))

private theorem continuousAt_coordinateTraceLower (a t M : ℝ) :
    ContinuousAt (coordinateTraceLower a t M) 0 := by
  unfold coordinateTraceLower
  have hc : ContinuousAt (fun s : ℝ => 1 + t * s) 0 := by fun_prop
  exact (hc.rpow_const (Or.inl (by simp))).mul (by fun_prop)

private theorem coordinateTraceLower_le {a t M s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (i : Fin n)
    {X : PSDCone n} (hX : traceReal X ≤ M) (μ : ProbabilityMeasure (PSDCone n))
    (hμ : HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) μ) :
    coordinateTraceLower a t M s ≤ ∫ Y, Real.exp (-s * traceReal Y) ∂(μ : Measure (PSDCone n)) := by
  let S : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul hs
  have h := hμ S hS
  simp only [S, laplaceTest_scalar] at h
  rw [h, covarianceLaplace, det_covarianceDenominator_coordinate]
  have hDet : (1 + (t : ℂ) * S i i).re = 1 + t * s := by
    simp only [S, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
      mul_one, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hDet]
  unfold coordinateTraceLower
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hDiff : (S - covarianceRiccati (coordinateCovariance t i) S).PosSemidef :=
    sub_covarianceRiccati_posSemidef (coordinateCovariance_posSemidef ht i) hS
  have hDiffTrace := trace_mul_re_nonneg X.property hDiff
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hDiffTrace
  have htrace : (X.val * S).trace.re = s * traceReal X := by
    simp only [S, mul_smul_comm, mul_one, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, traceReal]
  rw [htrace] at hDiffTrace
  exact (sub_nonneg.mp hDiffTrace).trans (mul_le_mul_of_nonneg_left hX hs)

theorem coordinate_laws_tight {a t M : ℝ} (ht : 0 ≤ t) (i : Fin n)
    {F : Set (ProbabilityMeasure (PSDCone n))}
    (hF : ∀ μ ∈ F, ∃ X : PSDCone n, traceReal X ≤ M ∧
      HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) μ) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (PSDCone n)) : Measure (PSDCone n)) | μ ∈ F} := by
  apply laws_tight_of_trace_laplace_lower (coordinateTraceLower a t M)
    (continuousAt_coordinateTraceLower a t M) (by simp [coordinateTraceLower])
  intro μ hμ s hs
  obtain ⟨X, hX, hL⟩ := hF μ hμ
  exact coordinateTraceLower_le ht hs i hX μ hL

/-- A law with the coordinate transform at positive definite starts suffices
to construct that coordinate transition on the whole closed PSD cone. -/
theorem exists_coordinateLaw_on_psd {a t : ℝ} (ht : 0 ≤ t) (i : Fin n)
    (hPD : ∀ X : PSDCone n, X.val.PosDef →
      ∃ μ : ProbabilityMeasure (PSDCone n),
        HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) μ) (X : PSDCone n) :
    ∃ μ : ProbabilityMeasure (PSDCone n),
      HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) μ :=
  exists_matrixLaplace_on_psd_of_posDef
    (fun Y => covarianceLaplace a (coordinateCovariance t i) Y.val)
    (fun S _ => continuous_covarianceLaplace_in_start a (coordinateCovariance t i) S)
    (fun _ _ => coordinate_laws_tight ht i) hPD X

theorem continuous_coordinateLaw {a t : ℝ} (ht : 0 ≤ t) (i : Fin n)
    (F : PSDCone n → ProbabilityMeasure (PSDCone n))
    (hF : ∀ X, HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) (F X)) :
    Continuous F := by
  apply continuous_of_hasMatrixLaplace F (fun X => covarianceLaplace a (coordinateCovariance t i) X.val)
    hF (fun S _ => continuous_covarianceLaplace_in_start a (coordinateCovariance t i) S)
    traceReal continuous_traceReal
  intro M
  let A := {μ : ProbabilityMeasure (PSDCone n) | ∃ X, traceReal X ≤ M ∧ F X = μ}
  have hT := coordinate_laws_tight (a := a) (M := M) (F := A) ht i (by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, hX, hF X⟩)
  convert hT using 1
  ext μ
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨F X, ⟨X, hX, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X, hX, rfl⟩

/-- Existence of a PSD Markov kernel for a single coordinate increment. -/
theorem exists_coordinateKernel {a t : ℝ} (ht : 0 ≤ t) (i : Fin n)
    (hPD : ∀ X : PSDCone n, X.val.PosDef →
      ∃ μ : ProbabilityMeasure (PSDCone n),
        HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) μ) :
    ∃ K : Kernel (PSDCone n) (PSDCone n), IsMarkovKernel K ∧
      ∀ (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef),
        (∫ Y, laplaceTest S hS Y ∂(K X)) = covarianceLaplace a (coordinateCovariance t i) X.val S := by
  choose F hF using exists_coordinateLaw_on_psd ht i hPD
  let hCont := continuous_coordinateLaw ht i F hF
  refine ⟨kernelOfProbabilityMap F hCont, inferInstance, ?_⟩
  intro X S hS
  exact hF X S hS

end

end LeanGateway.WishartBoundary
