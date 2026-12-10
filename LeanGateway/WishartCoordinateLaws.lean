module

public import LeanGateway.WishartSchurFactor
public import LeanGateway.WishartBoundary

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexOrder BigOperators

namespace LeanGateway.WishartCoordinateLaws

open WishartRankOne WishartLaplaceUniqueness WishartAffine WishartBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def permuteMatrix (e : Fin n ≃ Fin n) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := X.submatrix e e

def permuteCone (e : Fin n ≃ Fin n) (X : PSDCone n) : PSDCone n :=
  ⟨permuteMatrix e X.val, X.property.submatrix e⟩

theorem continuous_permuteCone (e : Fin n ≃ Fin n) : Continuous (permuteCone e) := by
  apply Continuous.subtype_mk
  unfold permuteMatrix
  fun_prop

@[simp] theorem permuteMatrix_mul (e : Fin n ≃ Fin n)
    (X S : Matrix (Fin n) (Fin n) ℂ) :
    permuteMatrix e X * permuteMatrix e S = permuteMatrix e (X * S) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

@[simp] theorem trace_permuteMatrix (e : Fin n ≃ Fin n)
    (X : Matrix (Fin n) (Fin n) ℂ) : (permuteMatrix e X).trace = X.trace := by
  unfold permuteMatrix Matrix.trace
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => X i i)

@[simp] theorem permuteMatrix_covarianceDenominator (e : Fin n ≃ Fin n)
    (Q S : Matrix (Fin n) (Fin n) ℂ) :
    covarianceDenominator (permuteMatrix e Q) (permuteMatrix e S) =
      permuteMatrix e (covarianceDenominator Q S) := by
  unfold covarianceDenominator
  rw [permuteMatrix_mul]
  ext i j
  simp [permuteMatrix, Matrix.one_apply, e.injective.eq_iff]

@[simp] theorem permuteMatrix_covarianceRiccati (e : Fin n ≃ Fin n)
    (Q S : Matrix (Fin n) (Fin n) ℂ) :
    covarianceRiccati (permuteMatrix e Q) (permuteMatrix e S) =
      permuteMatrix e (covarianceRiccati Q S) := by
  unfold covarianceRiccati
  rw [permuteMatrix_covarianceDenominator]
  unfold permuteMatrix
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]

theorem covarianceLaplace_permute (a : ℝ) (e : Fin n ≃ Fin n)
    (Q X S : Matrix (Fin n) (Fin n) ℂ) :
    covarianceLaplace a (permuteMatrix e Q) (permuteMatrix e X) (permuteMatrix e S) =
      covarianceLaplace a Q X S := by
  unfold covarianceLaplace
  rw [permuteMatrix_covarianceDenominator, permuteMatrix_covarianceRiccati,
    permuteMatrix_mul, trace_permuteMatrix]
  simp only [permuteMatrix, Matrix.det_submatrix_equiv_self]

@[simp] theorem permuteMatrix_swap_twice (i : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    permuteMatrix (Equiv.swap 0 i) (permuteMatrix (Equiv.swap 0 i) S) = S := by
  ext j k
  simp [permuteMatrix]

@[simp] theorem permuteMatrix_coordinateCovariance (t : ℝ) (i : Fin (n + 1)) :
    permuteMatrix (Equiv.swap 0 i) (coordinateCovariance t i) = coordinateCovariance t 0 := by
  unfold permuteMatrix coordinateCovariance
  change t • ((Matrix.single i i (1 : ℂ)).submatrix (Equiv.swap 0 i) (Equiv.swap 0 i)) = _
  simp only [Matrix.submatrix_single_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

/-- The checked Schur probability gives the zero-coordinate law at every
positive definite starting matrix, without choosing its factors measurably. -/
theorem exists_coordinateZeroLaw_posDef {β : ℝ} (hβ : 0 < β) {t : ℝ≥0} (ht : 0 < t)
    (X : PSDCone (n + 1)) (hX : X.val.PosDef) :
    ∃ μ : ProbabilityMeasure (PSDCone (n + 1)),
      HasMatrixLaplace (covarianceLaplace (β + n) (coordinateCovariance (t : ℝ) 0) X.val) μ := by
  obtain ⟨L, w, c, hL, hc, hEq⟩ := exists_schurCompletion_of_posDef X hX
  refine ⟨coordinateStepProbability hβ ht c.property L w, ?_⟩
  intro S hS
  change (∫ Y : PSDCone (n + 1), Real.exp (-(Y.val * S).trace.re)
    ∂(coordinateStepProbability hβ ht c.property L w).toMeasure) = _
  rw [hEq]
  exact integral_coordinateStepProbability_canonical hβ ht c L w S hS

/-- Permuting the coordinates supplies the genuine coordinate transition at
any selected coordinate, still for every real β>0. -/
theorem exists_coordinateLaw_posDef {β : ℝ} (hβ : 0 < β) {t : ℝ≥0} (ht : 0 < t)
    (i : Fin (n + 1)) (X : PSDCone (n + 1)) (hX : X.val.PosDef) :
    ∃ μ : ProbabilityMeasure (PSDCone (n + 1)),
      HasMatrixLaplace (covarianceLaplace (β + n) (coordinateCovariance (t : ℝ) i) X.val) μ := by
  let e := Equiv.swap (0 : Fin (n + 1)) i
  obtain ⟨μ, hμ⟩ := exists_coordinateZeroLaw_posDef hβ ht (permuteCone e X)
    (hX.submatrix e.injective)
  refine ⟨μ.map (permuteCone e), ?_⟩
  intro S hS
  change (∫ Y : PSDCone (n + 1), Real.exp (-(Y.val * S).trace.re)
    ∂μ.toMeasure.map (permuteCone e)) = _
  rw [integral_map (continuous_permuteCone e).measurable.aemeasurable (by fun_prop)]
  have hp (Y : PSDCone (n + 1)) : ((permuteCone e Y).val * S).trace =
      (Y.val * permuteMatrix e S).trace := by
    have h := trace_permuteMatrix e (Y.val * permuteMatrix e S)
    rw [← permuteMatrix_mul] at h
    simpa only [e, permuteMatrix_swap_twice, permuteCone] using h
  simp_rw [hp]
  have h := hμ (permuteMatrix e S) (hS.submatrix e)
  change (∫ Y : PSDCone (n + 1), Real.exp (-(Y.val * permuteMatrix e S).trace.re) ∂μ.toMeasure) = _ at h
  rw [h]
  have hc := covarianceLaplace_permute (β + n) e (coordinateCovariance (t : ℝ) i) X.val S
  simpa only [e, permuteMatrix_coordinateCovariance, permuteCone] using hc


end

end LeanGateway.WishartCoordinateLaws
