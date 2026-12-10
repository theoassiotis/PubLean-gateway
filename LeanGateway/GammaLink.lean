module

public import LeanGateway.AlternantPositivity
public import LeanGateway.ChamberAndreief
public import LeanGateway.ScalarLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace LeanGateway

theorem gammaLinkDensity_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (y : DChamber n) (x : CChamber n) : 0 ≤ gammaLinkDensity β y x := by
  have hxV : 0 ≤ vandermonde x.val := by
    rw [vandermonde, Matrix.det_vandermonde]
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr (x.property.1 (Finset.mem_Ioi.mp hj).le)
  have hyV : 0 < vandermonde (dReal y) := vandermonde_pos_of_strictMono (dReal_strictMono y)
  unfold gammaLinkDensity
  refine mul_nonneg (div_nonneg hxV hyV.le) ?_
  by_cases hx : ∀ i, 0 < x.val i
  · let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => x.val j ^ y.val i
    have hA : 0 ≤ A.det := by
      change 0 ≤ (Matrix.of (fun i j => x.val i ^ y.val j)).transpose.det
      rw [Matrix.det_transpose]
      exact generalizedVandermonde_det_nonneg x.property.1 x.property.2 y.property
    let r (i : Fin n) := (Real.Gamma ((y.val i : ℝ) + β))⁻¹
    let c (j : Fin n) := x.val j ^ (β - 1) * Real.exp (-x.val j)
    have hEq : (Matrix.of fun i j : Fin n => gammaDensity ((y.val i : ℝ) + β) (x.val j)) =
        Matrix.diagonal r * A * Matrix.diagonal c := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, A, r, c,
        gammaDensity, ite_eq_left (hx j)]
      rw [show (y.val i : ℝ) + β - 1 = (y.val i : ℝ) + (β - 1) by ring,
        Real.rpow_add (hx j), Real.rpow_natCast]
      ring
    rw [hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => by dsimp [r]; positivity) hA)
      (Finset.prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hx j).le _) (Real.exp_pos _).le)
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    have hj0 : x.val j = 0 := le_antisymm hj (x.property.2 j)
    rw [Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp [gammaDensity, hj0])]

theorem measurable_gammaLinkDensity {n : ℕ} (β : ℝ) (y : DChamber n) :
    Measurable (gammaLinkDensity β y) := by
  have hcoords (i : Fin n) : Measurable (fun x : CChamber n => x.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hV : Measurable (fun x : CChamber n => vandermonde x.val) := by
    apply Continuous.measurable
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => ((continuous_apply i).comp continuous_subtype_val).pow _
  have hG : Measurable (fun x : CChamber n => (Matrix.of fun i j : Fin n =>
      gammaDensity ((y.val i : ℝ) + β) (x.val j)).det) := by
    have hdet : Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) := by
      apply Continuous.matrix_det
      exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    apply hdet.measurable.comp
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_gammaDensity _).comp (hcoords j)
  exact (hV.div_const _).mul hG

theorem gammaLinkDensity_eq_andreief {n : ℕ} (β : ℝ) (y : DChamber n) (x : CChamber n) :
    gammaLinkDensity β y x =
      ExactSolIPS.andreiefIntegrand (fun i => gammaDensity ((y.val i : ℝ) + β))
        (fun j z => z ^ (j : ℕ)) x.val / vandermonde (dReal y) := by
  have hV : (Matrix.of fun i j : Fin n => x.val j ^ (i : ℕ)) =
      (Matrix.vandermonde x.val).transpose := rfl
  rw [gammaLinkDensity, ExactSolIPS.andreiefIntegrand, hV, Matrix.det_transpose, ← vandermonde]
  ring

private theorem gammaLinkMoment_det {n : ℕ} {β : ℝ} (hβ : 0 < β) (y : DChamber n) :
    (Matrix.of fun i j : Fin n =>
      ∫ z in Ioi (0 : ℝ), gammaDensity ((y.val i : ℝ) + β) z * z ^ (j : ℕ)).det =
        vandermonde (dReal y) := by
  let v (i : Fin n) := (y.val i : ℝ) + β
  have h : ∀ i j : Fin n,
      (∫ z in Ioi (0 : ℝ), gammaDensity ((y.val i : ℝ) + β) z * z ^ (j : ℕ)) =
        (ascPochhammer ℝ (j : ℕ)).eval (v i) := fun i j =>
    integral_gammaDensity_pow (by positivity) (j : ℕ)
  simp_rw [h]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j : Fin n => ascPochhammer ℝ (j : ℕ))
    (fun j => ascPochhammer_natDegree ℝ (j : ℕ))
    (fun j => monic_ascPochhammer ℝ (j : ℕ))]
  exact Matrix.det_vandermonde_add (dReal y) β

theorem gammaLinkDensity_integrable_and_integral_eq_one {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (y : DChamber n) :
    Integrable (gammaLinkDensity β y) (chamberVolume n) ∧
    (∫ x, gammaLinkDensity β y x ∂(chamberVolume n)) = 1 := by
  obtain ⟨hi, he⟩ := chamber_andreief (fun i => gammaDensity ((y.val i : ℝ) + β))
    (fun j z => z ^ (j : ℕ)) (fun i j => integrableOn_gammaDensity_pow (by positivity) (j : ℕ))
  constructor
  · convert hi.div_const (vandermonde (dReal y)) using 1
    funext x
    exact gammaLinkDensity_eq_andreief β y x
  · simp_rw [gammaLinkDensity_eq_andreief]
    rw [integral_div, he, gammaLinkMoment_det hβ y, div_self (discrete_vandermonde_ne_zero y)]

theorem gammaLink_isMarkovKernel (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsMarkovKernel (gammaLink n β) := by
  refine ⟨fun y => ⟨?_⟩⟩
  change ((chamberVolume n).withDensity (fun x => ENNReal.ofReal (gammaLinkDensity β y x)))
    univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ENNReal.toReal_eq_one_iff]
  rw [← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (gammaLinkDensity_nonneg hβ y))
    (measurable_gammaLinkDensity β y).aestronglyMeasurable]
  exact (gammaLinkDensity_integrable_and_integral_eq_one hβ y).2

/-- The trace tilt of the reverse link, with its Gamma exponent written as the
product of the row-shape and Vandermonde-degree contributions. -/
theorem gammaLinkDensity_trace_tilt {n : ℕ} {β s : ℝ} (hβ : 0 < β) (hs : 0 < 1 + s)
    (y : DChamber n) :
    Integrable (fun x => gammaLinkDensity β y x * Real.exp (-(s * ∑ i, x.val i)))
      (chamberVolume n) ∧
    (∫ x, gammaLinkDensity β y x * Real.exp (-(s * ∑ i, x.val i)) ∂(chamberVolume n)) =
      (∏ i, (1 / (1 + s)) ^ ((y.val i : ℝ) + β)) *
        ∏ j : Fin n, (1 / (1 + s)) ^ (j : ℝ) := by
  let a (i : Fin n) := (y.val i : ℝ) + β
  let f (i : Fin n) (z : ℝ) := gammaDensity (a i) z * Real.exp (-(s * z))
  let g (j : Fin n) (z : ℝ) := z ^ (j : ℕ)
  let r : ℝ := 1 / (1 + s)
  have ha (i : Fin n) : 0 < a i := by dsimp [a]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hfg (i j : Fin n) : IntegrableOn (fun z => f i z * g j z) (Ioi 0) := by
    simpa only [f, g, Real.rpow_natCast, mul_right_comm] using
      (integrableOn_gammaDensity_rpow_exp (a := a i) (q := (j : ℝ)) (s := s)
        (by positivity) hs)
  obtain ⟨hi, he⟩ := chamber_andreief f g hfg
  have hIntegrand (x : CChamber n) :
      gammaLinkDensity β y x * Real.exp (-(s * ∑ i, x.val i)) =
        ExactSolIPS.andreiefIntegrand f g x.val / vandermonde (dReal y) := by
    have hf : (Matrix.of fun i j : Fin n => f i (x.val j)) =
        (Matrix.of fun i j : Fin n => gammaDensity (a i) (x.val j)) *
          Matrix.diagonal (fun j => Real.exp (-(s * x.val j))) := by
      ext i j
      simp [f, Matrix.mul_diagonal]
    have hExp : Real.exp (-(s * ∑ j, x.val j)) = ∏ j, Real.exp (-(s * x.val j)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    rw [gammaLinkDensity_eq_andreief, ExactSolIPS.andreiefIntegrand,
      ExactSolIPS.andreiefIntegrand, hf, Matrix.det_mul, Matrix.det_diagonal, hExp]
    dsimp only [a, g]
    ring
  constructor
  · convert hi.div_const (vandermonde (dReal y)) using 1
    exact funext hIntegrand
  · simp_rw [hIntegrand]
    rw [integral_div, he]
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      ∫ z in Ioi (0 : ℝ), gammaDensity (a i) z * z ^ (j : ℕ)
    have hM : M.det = vandermonde (dReal y) := gammaLinkMoment_det hβ y
    have hV := discrete_vandermonde_ne_zero y
    have hWeighted : (Matrix.of fun i j : Fin n => ∫ z in Ioi (0 : ℝ), f i z * g j z) =
        Matrix.diagonal (fun i => r ^ a i) * M * Matrix.diagonal (fun j : Fin n => r ^ (j : ℝ)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, f, g, M]
      rw [show (fun z => gammaDensity (a i) z * Real.exp (-(s * z)) * z ^ (j : ℕ)) =
        (fun z => gammaDensity (a i) z * z ^ (j : ℕ) * Real.exp (-(s * z))) by
          funext z; ring]
      rw [integral_gammaDensity_pow_exp (ha i) hs, integral_gammaDensity_pow (ha i),
        ← gamma_ratio_eq_eval_ascPochhammer (ha i)]
      change r ^ (a i + (j : ℝ)) * Real.Gamma (a i + (j : ℝ)) / Real.Gamma (a i) =
        r ^ a i * (Real.Gamma (a i + (j : ℝ)) / Real.Gamma (a i)) * r ^ (j : ℝ)
      rw [Real.rpow_add hr]
      ring
    rw [hWeighted, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, hM]
    change ((∏ i, r ^ a i) * vandermonde (dReal y) * (∏ j : Fin n, r ^ (j : ℝ))) /
      vandermonde (dReal y) = _
    field_simp [hV]
    ring

end LeanGateway
