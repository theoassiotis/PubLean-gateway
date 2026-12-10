import LeanGateway.WishartMatrix
import LeanGateway.WishartConjugation
import LeanGateway.WishartFeller
import LeanGateway.WishartSpectrum

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace LeanGateway.WishartSpectrum

open WishartAffine WishartBoundary WishartLaplaceUniqueness WishartFeller

noncomputable section

variable {n : ℕ} {β : ℝ}

theorem shape_nonneg (hn : 0 < n) (hβ : 0 < β) : 0 ≤ shape β n := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold shape
  linarith

/-- The actual complex Wishart Markov semigroup on the closed PSD cone. -/
def criticalMatrixSemigroup (hn : 0 < n) (hβ : 0 < β) : ISDE.MarkovSemigroup (PSDCone n) where
  kernel := criticalMatrixKernel hn hβ
  markov _ := inferInstance
  zero := criticalMatrix_zero hn hβ
  add := criticalMatrix_add hn hβ

/-- The stationary complex Wishart Markov semigroup with drift toward equilibrium. -/
def stationaryMatrixSemigroup (hn : 0 < n) (hβ : 0 < β) : ISDE.MarkovSemigroup (PSDCone n) where
  kernel := stationaryMatrixKernel hn hβ
  markov _ := inferInstance
  zero := stationaryMatrix_zero hn hβ
  add := stationaryMatrix_add hn hβ

theorem criticalMatrixSemigroup_unitary (hn : 0 < n) (hβ : 0 < β) :
    UnitaryEquivariant (criticalMatrixSemigroup hn hβ) := by
  intro t U X
  exact affineKernel_equivariant (NNReal.coe_nonneg t) (criticalMatrixKernel hn hβ t)
    (criticalMatrixKernel_has_laplace hn hβ t) U (conjugate U) (continuous_conjugate U).measurable
    (conjugate_matrix U) X

theorem stationaryMatrixSemigroup_unitary (hn : 0 < n) (hβ : 0 < β) :
    UnitaryEquivariant (stationaryMatrixSemigroup hn hβ) := by
  intro t U X
  exact affineKernel_equivariant (NNReal.coe_nonneg (1 - decay t)) (stationaryMatrixKernel hn hβ t)
    (stationaryMatrixKernel_has_laplace hn hβ t) U (conjugate U) (continuous_conjugate U).measurable
    (conjugate_matrix U) X

theorem criticalMatrixSemigroup_isFeller (hn : 0 < n) (hβ : 0 < β) :
    ISDE.IsFeller (criticalMatrixSemigroup hn hβ) :=
  critical_isFeller_of_hasAffineKernelLaplace (criticalMatrixSemigroup hn hβ)
    (shape_nonneg hn hβ) (criticalMatrixKernel_has_laplace hn hβ)

theorem stationaryMatrixSemigroup_isFeller (hn : 0 < n) (hβ : 0 < β) :
    ISDE.IsFeller (stationaryMatrixSemigroup hn hβ) :=
  stationary_isFeller_of_hasAffineKernelLaplace (stationaryMatrixSemigroup hn hβ)
    (shape_nonneg hn hβ) (stationaryMatrixKernel_has_laplace hn hβ)

def criticalSpectralSemigroup (hn : 0 < n) (hβ : 0 < β) : ISDE.MarkovSemigroup (CChamber n) :=
  spectralSemigroup (criticalMatrixSemigroup hn hβ) (criticalMatrixSemigroup_unitary hn hβ)

def stationarySpectralSemigroup (hn : 0 < n) (hβ : 0 < β) : ISDE.MarkovSemigroup (CChamber n) :=
  spectralSemigroup (stationaryMatrixSemigroup hn hβ) (stationaryMatrixSemigroup_unitary hn hβ)

/-- Strong continuity of the critical matrix eigenvalue Feller semigroup. -/
theorem criticalSpectral_isFellerMarkovSemigroup (hn : 0 < n) (hβ : 0 < β) :
    IsFellerMarkovSemigroup (criticalSpectralSemigroup hn hβ).kernel :=
  isFellerMarkovSemigroup_spectralSemigroup _ (criticalMatrixSemigroup_isFeller hn hβ)
    (criticalMatrixSemigroup_unitary hn hβ)

/-- Strong continuity of the stationary matrix eigenvalue Feller semigroup. -/
theorem stationarySpectral_isFellerMarkovSemigroup (hn : 0 < n) (hβ : 0 < β) :
    IsFellerMarkovSemigroup (stationarySpectralSemigroup hn hβ).kernel :=
  isFellerMarkovSemigroup_spectralSemigroup _ (stationaryMatrixSemigroup_isFeller hn hβ)
    (stationaryMatrixSemigroup_unitary hn hβ)

end

end LeanGateway.WishartSpectrum
