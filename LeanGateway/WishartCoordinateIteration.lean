module

public import LeanGateway.WishartCovarianceKernel
public import LeanGateway.WishartCoordinateKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder ENNReal ProbabilityTheory

namespace LeanGateway.WishartCovarianceKernel
open WishartLaplaceUniqueness WishartAffine WishartBoundary
noncomputable section
variable {n : ℕ}

/-- A positive-definite-start coordinate construction suffices for a full PSD scalar-covariance kernel. -/
theorem exists_scalarCovarianceKernel_of_coordinateLaws {a t : ℝ} (ht : 0 ≤ t)
    (hPD : ∀ i : Fin n, ∀ X : PSDCone n, X.val.PosDef →
      ∃ μ : ProbabilityMeasure (PSDCone n),
        HasMatrixLaplace (covarianceLaplace a (coordinateCovariance t i) X.val) μ) :
    ∃ K : Kernel (PSDCone n) (PSDCone n), IsMarkovKernel K ∧
      ∀ (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef),
        (∫ Y, laplaceTest S hS Y ∂K X) = covarianceLaplace a (t • 1) X.val S := by
  classical
  choose K hK hL using fun i : Fin n => exists_coordinateKernel ht i (hPD i)
  let is := List.ofFn (fun i : Fin n => i)
  refine ⟨covarianceKernelFold K is, covarianceKernelFold_markov K is (fun i _ => hK i), ?_⟩
  intro X S hS
  have h := integral_covarianceKernelFold a (coordinateCovariance t) K is
    (fun i _ => WishartAffine.coordinateCovariance_posSemidef ht i) (fun i _ => hK i)
    (fun i _ => hL i) X S hS
  simpa only [is, List.map_ofFn, Function.comp_apply, List.sum_ofFn, sum_coordinateCovariance] using h


end
end LeanGateway.WishartCovarianceKernel
