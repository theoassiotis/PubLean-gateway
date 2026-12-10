module

public import LeanGateway.WishartCoordinateIteration
public import LeanGateway.WishartSemigroupAlgebra
public import LeanGateway.WishartCoordinateLaws

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal ProbabilityTheory

namespace LeanGateway.WishartBoundary

open WishartAffine WishartLaplaceUniqueness WishartCovarianceKernel

noncomputable section

variable {n : ℕ}

theorem covarianceLaplace_scalarCovariance (a t : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) :
    covarianceLaplace a (t • 1) X S = laplace a 1 t X S := by
  simp only [covarianceLaplace, laplace, covarianceDenominator_scalar, prefactor,
    covarianceRiccati_scalar, affineRiccati, one_smul]

/-- The finite coordinate construction produces a scalar-covariance affine transition. -/
theorem exists_criticalMatrixKernel_of_coordinates {a : ℝ} (t : ℝ≥0)
    (hPD : ∀ i : Fin n, ∀ X : PSDCone n, X.val.PosDef →
      ∃ μ : ProbabilityMeasure (PSDCone n),
        HasMatrixLaplace (covarianceLaplace a (coordinateCovariance (t : ℝ) i) X.val) μ) :
    ∃ K : Kernel (PSDCone n) (PSDCone n), IsMarkovKernel K ∧ HasAffineKernelLaplace a 1 (t : ℝ) K := by
  obtain ⟨K, hK, hL⟩ := exists_scalarCovarianceKernel_of_coordinateLaws (NNReal.coe_nonneg t) hPD
  exact ⟨K, hK, fun X S hS => (hL X S hS).trans (covarianceLaplace_scalarCovariance a t X.val S)⟩

/-- Affine Wishart transforms characterize both semigroup laws, including time zero. -/
theorem criticalMatrixKernel_add {a : ℝ}
    (K : ℝ≥0 → Kernel (PSDCone n) (PSDCone n))
    (hMarkov : ∀ t, IsMarkovKernel (K t))
    (hL : ∀ t : ℝ≥0, HasAffineKernelLaplace a 1 (t : ℝ) (K t)) (s t : ℝ≥0) :
    K (s + t) = K t ∘ₖ K s := by
  have := hMarkov (s + t)
  have := hMarkov s
  have := hMarkov t
  apply affineKernel_unique (hL (s + t))
  simpa only [mul_one, NNReal.coe_add] using affineKernel_comp_laplace
    (by norm_num : (0 : ℝ) ≤ 1) (NNReal.coe_nonneg s) (NNReal.coe_nonneg t) (hL s) (hL t)

theorem criticalMatrixKernel_zero {a : ℝ} {K : Kernel (PSDCone n) (PSDCone n)}
    [IsMarkovKernel K] (hL : HasAffineKernelLaplace a 1 0 K) : K = Kernel.id :=
  affineKernel_unique hL (id_has_affine_laplace a)

theorem stationaryMatrixKernel_zero {a : ℝ} {K : Kernel (PSDCone n) (PSDCone n)}
    [IsMarkovKernel K]
    (hL : HasAffineKernelLaplace a (decay 0 : ℝ) ((1 - decay 0 : ℝ≥0) : ℝ) K) :
    K = Kernel.id := by
  apply criticalMatrixKernel_zero (a := a)
  have hd : decay 0 = 1 := by
    apply NNReal.eq
    change Real.exp (-0) = 1
    simp
  simpa [hd] using hL

theorem stationaryMatrixKernel_add {a : ℝ}
    (K : ℝ≥0 → Kernel (PSDCone n) (PSDCone n))
    (hMarkov : ∀ t, IsMarkovKernel (K t))
    (hL : ∀ t : ℝ≥0, HasAffineKernelLaplace a (decay t : ℝ) ((1 - decay t : ℝ≥0) : ℝ) (K t))
    (s t : ℝ≥0) : K (s + t) = K t ∘ₖ K s := by
  have := hMarkov (s + t)
  have := hMarkov s
  have := hMarkov t
  apply affineKernel_unique (hL (s + t))
  have he : (decay (s + t) : ℝ) = (decay s : ℝ) * (decay t : ℝ) := by
    change Real.exp (-((s : ℝ) + (t : ℝ))) = Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ))
    rw [neg_add, Real.exp_add]
  have hv : ((1 - decay (s + t) : ℝ≥0) : ℝ) =
      ((1 - decay s : ℝ≥0) : ℝ) * (decay t : ℝ) + ((1 - decay t : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_sub (decay_le_one _), NNReal.coe_one, he]
    ring
  rw [he, hv]
  exact affineKernel_comp_laplace (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (NNReal.coe_nonneg _) (hL s) (hL t)

/-- Full-range complex Wishart transitions with scalar covariance on every
closed positive semidefinite matrix start. -/
theorem exists_criticalMatrixKernel (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    ∃ K : Kernel (PSDCone n) (PSDCone n), IsMarkovKernel K ∧
      HasAffineKernelLaplace (shape β n) 1 (t : ℝ) K := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact ⟨Kernel.id, inferInstance, id_has_affine_laplace _⟩
  cases n with
  | zero => omega
  | succ m =>
    have hshape : shape β (m + 1) = β + (m : ℝ) := by
      simp only [shape, Nat.cast_succ]
      ring
    apply exists_criticalMatrixKernel_of_coordinates t
    intro i X hX
    rw [hshape]
    exact WishartCoordinateLaws.exists_coordinateLaw_posDef hβ ht i X hX

/-- The critical Wishart transition, characterized by its checked affine Laplace transform. -/
def criticalMatrixKernel (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    Kernel (PSDCone n) (PSDCone n) := Classical.choose (exists_criticalMatrixKernel hn hβ t)

instance criticalMatrixKernel_markov (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    IsMarkovKernel (criticalMatrixKernel hn hβ t) :=
  (Classical.choose_spec (exists_criticalMatrixKernel hn hβ t)).1

theorem criticalMatrixKernel_has_laplace (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    HasAffineKernelLaplace (shape β n) 1 (t : ℝ) (criticalMatrixKernel hn hβ t) :=
  (Classical.choose_spec (exists_criticalMatrixKernel hn hβ t)).2

@[simp] theorem criticalMatrix_zero (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    criticalMatrixKernel hn hβ 0 = Kernel.id :=
  criticalMatrixKernel_zero (criticalMatrixKernel_has_laplace hn hβ 0)

theorem criticalMatrix_add (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (s t : ℝ≥0) :
    criticalMatrixKernel hn hβ (s + t) =
      criticalMatrixKernel hn hβ t ∘ₖ criticalMatrixKernel hn hβ s :=
  criticalMatrixKernel_add (criticalMatrixKernel hn hβ) (fun _ => inferInstance)
    (criticalMatrixKernel_has_laplace hn hβ) s t

/-- The stationary complex Wishart transition, via time change and spatial dilation. -/
def stationaryMatrixKernel (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    Kernel (PSDCone n) (PSDCone n) :=
  psdDilationKernel (decay t) ∘ₖ criticalMatrixKernel hn hβ (stationaryClock t)

instance stationaryMatrixKernel_markov (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    IsMarkovKernel (stationaryMatrixKernel hn hβ t) := inferInstanceAs (IsMarkovKernel (_ ∘ₖ _))

theorem stationaryMatrixKernel_has_laplace (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    HasAffineKernelLaplace (shape β n) (decay t : ℝ) ((1 - decay t : ℝ≥0) : ℝ)
      (stationaryMatrixKernel hn hβ t) :=
  psdDilationKernel_comp_stationary_laplace (shape β n) (criticalMatrixKernel hn hβ)
    (fun _ => inferInstance) (criticalMatrixKernel_has_laplace hn hβ) t

@[simp] theorem stationaryMatrix_zero (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    stationaryMatrixKernel hn hβ 0 = Kernel.id :=
  stationaryMatrixKernel_zero (stationaryMatrixKernel_has_laplace hn hβ 0)

theorem stationaryMatrix_add (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (s t : ℝ≥0) :
    stationaryMatrixKernel hn hβ (s + t) =
      stationaryMatrixKernel hn hβ t ∘ₖ stationaryMatrixKernel hn hβ s :=
  stationaryMatrixKernel_add (stationaryMatrixKernel hn hβ) (fun _ => inferInstance)
    (stationaryMatrixKernel_has_laplace hn hβ) s t

end

end LeanGateway.WishartBoundary
