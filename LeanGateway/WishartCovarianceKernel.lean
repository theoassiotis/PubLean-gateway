module

public import LeanGateway.WishartCovarianceCompose
public import LeanGateway.WishartBoundary
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder ENNReal ProbabilityTheory

namespace LeanGateway.WishartCovarianceKernel

open WishartLaplaceUniqueness WishartAffine WishartBoundary

noncomputable section
variable {n : ℕ}

/-- Markov kernels with covariance transforms compose by covariance addition. -/
theorem hasMatrixLaplace_comp (a : ℝ) {Q T : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hT : T.PosSemidef)
    (KQ KT : Kernel (PSDCone n) (PSDCone n)) [IsMarkovKernel KQ] [IsMarkovKernel KT]
    (hKQ : ∀ X, HasMatrixLaplace (covarianceLaplace a Q X.val) ⟨KQ X, inferInstance⟩)
    (hKT : ∀ X, HasMatrixLaplace (covarianceLaplace a T X.val) ⟨KT X, inferInstance⟩)
    (X : PSDCone n) :
    HasMatrixLaplace (covarianceLaplace a (Q + T) X.val) ⟨(KT ∘ₖ KQ) X, inferInstance⟩ := by
  intro S hS
  change (∫ Y, laplaceTest S hS Y ∂(KT ∘ₖ KQ) X) = covarianceLaplace a (Q + T) X.val S
  have hi : Integrable (laplaceTest S hS) ((KT ∘ₖ KQ) X) :=
    (laplaceTest S hS).integrable (μ := (KT ∘ₖ KQ) X)
  rw [Kernel.integral_comp hi]
  have he (Y : PSDCone n) : (∫ Z, laplaceTest S hS Z ∂KT Y) = covarianceLaplace a T Y.val S := hKT Y S hS
  simp_rw [he]
  simp only [covarianceLaplace]
  rw [integral_const_mul]
  have hR := covarianceRiccati_posSemidef hT hS
  have hL := hKQ X (covarianceRiccati T S) hR
  change (∫ Y, Real.exp (-(Y.val * covarianceRiccati T S).trace.re) ∂KQ X) =
    covarianceLaplace a Q X.val (covarianceRiccati T S) at hL
  rw [hL]
  exact covariance_laplace_cocycle a X.val hQ hT hS

theorem covariance_kernel_comp (a : ℝ) {Q T : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hT : T.PosSemidef)
    (KQ KT Ksum : Kernel (PSDCone n) (PSDCone n))
    [IsMarkovKernel KQ] [IsMarkovKernel KT] [IsMarkovKernel Ksum]
    (hKQ : ∀ X, HasMatrixLaplace (covarianceLaplace a Q X.val) ⟨KQ X, inferInstance⟩)
    (hKT : ∀ X, HasMatrixLaplace (covarianceLaplace a T X.val) ⟨KT X, inferInstance⟩)
    (hKsum : ∀ X, HasMatrixLaplace (covarianceLaplace a (Q + T) X.val) ⟨Ksum X, inferInstance⟩) :
    KT ∘ₖ KQ = Ksum := by
  apply Kernel.ext
  intro X
  have h := matrixLaplace_unique (hasMatrixLaplace_comp a hQ hT KQ KT hKQ hKT X) (hKsum X)
  exact congrArg Subtype.val h

/-- Apply a finite list of kernels in its listed order. -/
def covarianceKernelFold {ι : Type*} (K : ι → Kernel (PSDCone n) (PSDCone n)) (is : List ι) :
    Kernel (PSDCone n) (PSDCone n) :=
  is.foldr (fun i P => P ∘ₖ K i) Kernel.id

theorem covarianceKernelFold_markov {ι : Type*} (K : ι → Kernel (PSDCone n) (PSDCone n))
    (is : List ι) (hK : ∀ i ∈ is, IsMarkovKernel (K i)) : IsMarkovKernel (covarianceKernelFold K is) := by
  revert hK
  induction is with
  | nil => intro _; change IsMarkovKernel Kernel.id; infer_instance
  | cons i is ih =>
    intro hK
    let : IsMarkovKernel (K i) := hK i (by simp)
    let : IsMarkovKernel (covarianceKernelFold K is) := ih (fun j hj => hK j (by simp [hj]))
    change IsMarkovKernel (covarianceKernelFold K is ∘ₖ K i)
    infer_instance

/-- Finite covariance updates have exactly the transform of the sum of their covariances. -/
theorem integral_covarianceKernelFold {ι : Type*} (a : ℝ)
    (Q : ι → Matrix (Fin n) (Fin n) ℂ) (K : ι → Kernel (PSDCone n) (PSDCone n))
    (is : List ι) (hQ : ∀ i ∈ is, (Q i).PosSemidef)
    (hK : ∀ i ∈ is, IsMarkovKernel (K i))
    (hL : ∀ i ∈ is, ∀ (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef),
      (∫ Y, laplaceTest S hS Y ∂K i X) = covarianceLaplace a (Q i) X.val S)
    (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    (∫ Y, laplaceTest S hS Y ∂covarianceKernelFold K is X) =
      covarianceLaplace a (is.map Q).sum X.val S := by
  revert hQ hK hL X S hS
  induction is with
  | nil =>
    intro _ _ _ X S hS
    simp [covarianceKernelFold, covarianceLaplace, covarianceDenominator, covarianceRiccati, Kernel.id_apply, laplaceTest]
  | cons i is ih =>
    intro hQ hK hL X S hS
    have hQt : ∀ j ∈ is, (Q j).PosSemidef := fun j hj => hQ j (by simp [hj])
    have hKt : ∀ j ∈ is, IsMarkovKernel (K j) := fun j hj => hK j (by simp [hj])
    have hLt : ∀ j ∈ is, ∀ (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef),
        (∫ Y, laplaceTest S hS Y ∂K j X) = covarianceLaplace a (Q j) X.val S :=
      fun j hj => hL j (by simp [hj])
    have hsum : (is.map Q).sum.PosSemidef := posSemidef_list_sum _ (by
      intro R hR
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hR
      exact hQt j hj)
    let : IsMarkovKernel (K i) := hK i (by simp)
    let : IsMarkovKernel (covarianceKernelFold K is) := covarianceKernelFold_markov K is hKt
    have h := hasMatrixLaplace_comp a (hQ i (by simp)) hsum (K i) (covarianceKernelFold K is)
      (fun X S hS => hL i (by simp) X S hS)
      (fun X S hS => ih hQt hKt hLt X S hS) X S hS
    change (∫ Y, laplaceTest S hS Y ∂(covarianceKernelFold K is ∘ₖ K i) X) =
      covarianceLaplace a (Q i + (is.map Q).sum) X.val S at h
    simpa only [covarianceKernelFold, List.foldr_cons, List.map_cons, List.sum_cons] using h


end
end LeanGateway.WishartCovarianceKernel
