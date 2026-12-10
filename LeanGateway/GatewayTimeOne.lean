module

public import LeanGateway.GammaLink
public import LeanGateway.DiscreteScalar
public import LeanGateway.DiscreteDeterminant
public import LeanGateway.SemigroupRelations

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace LeanGateway

@[simp] theorem poissonLink_singleton {n : ℕ} (x : CChamber n) (y : DChamber n) :
    poissonLink n x {y} = ENNReal.ofReal (poissonLinkMass x y) := by
  rw [poissonLink_apply, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
  simp

private theorem gammaPoisson_product_eq {n : ℕ} (β : ℝ)
    (y z : DChamber n) (x : CChamber n) :
    gammaLinkDensity β y x * poissonLinkMass x z =
      (vandermonde (dReal z) / vandermonde (dReal y)) *
        ExactSolIPS.andreiefIntegrand (fun i => gammaDensity ((y.val i : ℝ) + β))
          (fun j v => poissonMass v (z.val j)) x.val := by
  by_cases hx : CollisionFree x
  · have hV := vandermonde_ne_zero hx
    have hTranspose : (Matrix.of fun i j : Fin n => poissonMass (x.val i) (z.val j)) =
        (Matrix.of fun i j : Fin n => poissonMass (x.val j) (z.val i)).transpose := rfl
    rw [gammaLinkDensity, poissonLink_determinant n x z hx,
      ExactSolIPS.andreiefIntegrand, hTranspose, Matrix.det_transpose]
    field_simp [hV]
  · have hNI : ¬ Function.Injective x.val := fun hi =>
      hx (x.property.1.strictMono_of_injective hi)
    have hV : vandermonde x.val = 0 := Matrix.det_vandermonde_eq_zero_iff.mpr
      (Function.not_injective_iff.mp hNI)
    simp [gammaLinkDensity, hV, ExactSolIPS.andreiefIntegrand_eq_zero_of_not_injective _ _ _ hNI]

private theorem gammaPoisson_integral {n : ℕ} {β : ℝ} (hβ : 0 < β) (y z : DChamber n) :
    Integrable (fun x => gammaLinkDensity β y x * poissonLinkMass x z) (chamberVolume n) ∧
    (∫ x, gammaLinkDensity β y x * poissonLinkMass x z ∂(chamberVolume n)) =
      discreteAffineDensity β 1 1 y z := by
  let f (i : Fin n) := gammaDensity ((y.val i : ℝ) + β)
  let g (j : Fin n) (z' : ℝ) := poissonMass z' (z.val j)
  have hfg (i j : Fin n) : IntegrableOn (fun z' => f i z' * g j z') (Ioi 0) := by
    simpa only [f, g, one_mul] using
      integrableOn_gammaDensity_poissonMass (by positivity : 0 < (y.val i : ℝ) + β)
        (by norm_num : 0 ≤ (1 : ℝ)) (z.val j)
  obtain ⟨hi, he⟩ := chamber_andreief f g hfg
  have hEntries (i j : Fin n) : (∫ z' in Ioi (0 : ℝ), f i z' * g j z') =
      affineDiscreteMass β 1 1 (y.val i) (z.val j) := by
    rw [affineDiscreteMass_one_one hβ]
    simpa only [f, g, one_mul, add_comm β] using
      integral_gammaDensity_poissonMass (by positivity : 0 < (y.val i : ℝ) + β)
        (by norm_num : 0 ≤ (1 : ℝ)) (z.val j)
  constructor
  · convert hi.const_mul (vandermonde (dReal z) / vandermonde (dReal y)) using 1
    exact funext (gammaPoisson_product_eq β y z)
  · have heq : (fun x => gammaLinkDensity β y x * poissonLinkMass x z) =
        fun x : CChamber n => (vandermonde (dReal z) / vandermonde (dReal y)) *
          ExactSolIPS.andreiefIntegrand f g x.val := funext (gammaPoisson_product_eq β y z)
    rw [heq, integral_const_mul, he]
    simp only [hEntries, discreteAffineDensity, NNReal.coe_one, one_pow, inv_one, one_mul]

/-- The reverse-then-forward composition in Remark 1.6, equation (13). -/
theorem remark16_reverse (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    poissonLink n ∘ₖ gammaLink n β = nonstationaryD n β 1 := by
  apply Kernel.ext
  intro y
  apply Measure.ext_of_singleton
  intro z
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton z)]
  rw [nonstationaryD, ite_eq_right one_ne_zero, discreteAffine_singleton]
  simp only [poissonLink_singleton]
  change (∫⁻ x, ENNReal.ofReal (poissonLinkMass x z) ∂((chamberVolume n).withDensity
    (fun x => ENNReal.ofReal (gammaLinkDensity β y x)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (f := fun x => ENNReal.ofReal (gammaLinkDensity β y x))
    (ENNReal.measurable_ofReal.comp (measurable_gammaLinkDensity β y))
    (g := fun x => ENNReal.ofReal (poissonLinkMass x z))
    (ENNReal.measurable_ofReal.comp (continuous_poissonLinkMass z).measurable)]
  simp only [Pi.mul_apply]
  simp_rw [← ENNReal.ofReal_mul (gammaLinkDensity_nonneg hβ y _)]
  obtain ⟨hi, hIntegral⟩ := gammaPoisson_integral hβ y z
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (gammaLinkDensity_nonneg hβ y x) (poissonLinkMass_nonneg x z)),
    hIntegral]

/-- Both kernel identities from Remark 1.6. -/
theorem remark16 : Remark16 := by
  intro n β _ hβ
  exact ⟨remark16_forward n β, remark16_reverse n hβ⟩

end LeanGateway
