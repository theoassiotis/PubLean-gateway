module

public import LeanGateway.WishartBoundary
public import LeanGateway.SemigroupRelations
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal ProbabilityTheory

namespace LeanGateway.WishartBoundary

open WishartAffine WishartLaplaceUniqueness

noncomputable section

variable {n : ℕ}

/-- The exact affine transform of a matrix transition kernel on the PSD cone. -/
def HasAffineKernelLaplace (a u v : ℝ) (K : Kernel (PSDCone n) (PSDCone n)) : Prop :=
  ∀ (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef),
    (∫ Y, laplaceTest S hS Y ∂(K X)) = laplace a u v X.val S

theorem affineKernel_unique {a u v : ℝ} {K L : Kernel (PSDCone n) (PSDCone n)}
    [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : HasAffineKernelLaplace a u v K) (hL : HasAffineKernelLaplace a u v L) : K = L := by
  apply Kernel.ext
  intro X
  exact measure_eq_of_psd_laplace_eq (K X) (L X) (fun S hS => (hK X S hS).trans (hL X S hS).symm)

/-- Chapman–Kolmogorov for any probability kernels carrying the affine matrix transforms. -/
theorem affineKernel_comp_laplace {a u₁ u₂ v₁ v₂ : ℝ}
    {K₁ K₂ : Kernel (PSDCone n) (PSDCone n)} [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hK₁ : HasAffineKernelLaplace a u₁ v₁ K₁) (hK₂ : HasAffineKernelLaplace a u₂ v₂ K₂) :
    HasAffineKernelLaplace a (u₁ * u₂) (v₁ * u₂ + v₂) (K₂ ∘ₖ K₁) := by
  intro X S hS
  have hU : (affineRiccati u₂ v₂ S).PosSemidef := affineRiccati_posSemidef hu₂ hv₂ hS
  have hI : Integrable (fun Y => laplaceTest S hS Y) ((K₂ ∘ₖ K₁) X) :=
    (laplaceTest S hS).integrable (μ := (K₂ ∘ₖ K₁) X)
  rw [Kernel.integral_comp hI]
  simp_rw [hK₂ _ S hS]
  change (∫ Y, prefactor a v₂ S * laplaceTest (affineRiccati u₂ v₂ S) hU Y ∂(K₁ X)) = _
  rw [integral_const_mul, hK₁ X _ hU]
  exact laplace_cocycle a u₁ u₂ v₁ v₂ hv₁ hv₂ hu₂ X.val S hS

def psdDilation (u : ℝ≥0) (X : PSDCone n) : PSDCone n :=
  ⟨(u : ℝ) • X.val, X.property.smul u.property⟩

theorem continuous_psdDilation (u : ℝ≥0) : Continuous (psdDilation (n := n) u) := by
  apply Continuous.subtype_mk
  exact (show Continuous (fun _ : PSDCone n => (u : ℝ)) from continuous_const).smul continuous_subtype_val

def psdDilationKernel (u : ℝ≥0) : Kernel (PSDCone n) (PSDCone n) :=
  Kernel.deterministic (psdDilation u) (continuous_psdDilation u).measurable

instance psdDilationKernel_markov (u : ℝ≥0) : IsMarkovKernel (psdDilationKernel (n := n) u) :=
  inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))

@[simp] theorem psdDilationKernel_one : psdDilationKernel (n := n) 1 = Kernel.id := by
  unfold psdDilationKernel Kernel.id
  apply Kernel.deterministic_congr
  funext X
  apply Subtype.ext
  change ((1 : ℝ) • X.val) = X.val
  exact one_smul ℝ X.val

theorem psdDilationKernel_has_laplace (a : ℝ) (u : ℝ≥0) :
    HasAffineKernelLaplace a (u : ℝ) 0 (psdDilationKernel (n := n) u) := by
  intro X S hS
  change (∫ Y, laplaceTest S hS Y ∂Kernel.deterministic (psdDilation u)
    (continuous_psdDilation u).measurable X) = _
  rw [Kernel.deterministic_apply, integral_dirac]
  change Real.exp (-(((u : ℝ) • X.val) * S).trace.re) = _
  simp only [laplace, prefactor, denominator_zero, Matrix.det_one, Complex.one_re, Real.one_rpow,
    one_mul, affineRiccati, riccati_zero, smul_mul_assoc, mul_smul_comm]

theorem id_has_affine_laplace (a : ℝ) :
    HasAffineKernelLaplace a 1 0 (Kernel.id : Kernel (PSDCone n) (PSDCone n)) := by
  simpa using psdDilationKernel_has_laplace (n := n) a 1

/-- A spatial dilation after a critical transition produces the stationary affine parameters. -/
theorem psdDilationKernel_comp_stationary_laplace (a : ℝ)
    (K : ℝ≥0 → Kernel (PSDCone n) (PSDCone n))
    (hMarkov : ∀ t, IsMarkovKernel (K t))
    (hLap : ∀ t : ℝ≥0, HasAffineKernelLaplace a 1 (t : ℝ) (K t)) (t : ℝ≥0) :
    HasAffineKernelLaplace a (decay t : ℝ) ((1 - decay t : ℝ≥0) : ℝ)
      (psdDilationKernel (decay t) ∘ₖ K (stationaryClock t)) := by
  have := hMarkov (stationaryClock t)
  have he : (stationaryClock t : ℝ) * (decay t : ℝ) + 0 = ((1 - decay t : ℝ≥0) : ℝ) := by
    rw [add_zero, mul_comm, ← NNReal.coe_mul, decay_mul_stationaryClock]
  simpa only [one_mul, he] using affineKernel_comp_laplace (NNReal.coe_nonneg (decay t))
    (NNReal.coe_nonneg (stationaryClock t)) le_rfl (hLap (stationaryClock t))
    (psdDilationKernel_has_laplace a (decay t))

end

end LeanGateway.WishartBoundary
