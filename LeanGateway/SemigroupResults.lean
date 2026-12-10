import LeanGateway.ContinuousSmallTime
import LeanGateway.ContinuousSemigroup
import LeanGateway.DiscreteStrongFeller
import LeanGateway.WishartIdentificationResults

namespace LeanGateway

/-- The closed-chamber critical continuous family is a Feller–Markov semigroup. -/
theorem nonstationaryC_isFellerMarkovSemigroup {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    IsFellerMarkovSemigroup (nonstationaryC n β) :=
  ⟨nonstationaryC_zero n β, nonstationaryC_comp hβ, nonstationaryC_isFellerMarkov hβ,
    nonstationaryC_strong_atZero hβ⟩

/-- The closed-chamber stationary continuous family is a Feller–Markov semigroup. -/
theorem stationaryC_isFellerMarkovSemigroup {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    IsFellerMarkovSemigroup (stationaryC n β) :=
  ⟨stationaryC_zero n β, stationaryC_comp hβ, stationaryC_isFellerMarkov hβ,
    stationaryC_strong_atZero hβ⟩

/-- Proposition 1.3, including the positive-time determinantal transition. -/
theorem proposition13 : Proposition13 := by
  intro n β hn hβ
  have hC : IsFellerMarkovSemigroup (nonstationaryC n β) := by
    rw [← WishartSpectrum.criticalSpectralKernel_eq_nonstationaryC hn hβ]
    exact WishartSpectrum.criticalSpectral_isFellerMarkovSemigroup hn hβ
  exact ⟨hC, nonstationaryD_isFellerMarkovSemigroup hβ,
    fun _ ht => nonstationaryC_hasContinuousDetDensity hβ ht⟩

/-- Proposition 1.7, including the stationary determinantal transition. -/
theorem proposition17 : Proposition17 := by
  intro n β σ hn hβ hσ
  have hC : IsFellerMarkovSemigroup (stationaryC n β) := by
    rw [← WishartSpectrum.stationarySpectralKernel_eq_stationaryC hn hβ]
    exact WishartSpectrum.stationarySpectral_isFellerMarkovSemigroup hn hβ
  exact ⟨poissonLinkScaled_isFellerMarkov n σ hσ, hC,
    stationaryD_isFellerMarkovSemigroup hβ σ, fun _ ht => stationaryC_hasContinuousDetDensity hβ ht⟩

end LeanGateway
