module

public import LeanGateway.GammaLink
public import LeanGateway.DiscreteDeterminant

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LeanGateway

noncomputable section

/-- The packed increasing configuration. -/
def ensembleStaircase (n : ℕ) : DChamber n :=
  ⟨fun i => i.val, fun _ _ hij => hij⟩

def laguerreNormalizer (n : ℕ) (β : ℝ) : ℝ :=
  vandermonde (dReal (ensembleStaircase n)) *
    ∏ i : Fin n, Real.Gamma (β + (i : ℝ)) / Real.Gamma β

theorem laguerreNormalizer_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < laguerreNormalizer n β := by
  apply mul_pos (discrete_vandermonde_pos _)
  exact Finset.prod_pos fun i _ => div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos hβ)

private theorem gammaDensity_add_nat_mul_ratio {β : ℝ} (hβ : 0 < β) (k : ℕ) (z : ℝ) :
    (Real.Gamma (β + (k : ℝ)) / Real.Gamma β) * gammaDensity (β + (k : ℝ)) z =
      z ^ k * gammaDensity β z := by
  by_cases hz : 0 < z
  · simp only [gammaDensity, ite_eq_left hz]
    rw [show β + (k : ℝ) - 1 = (k : ℝ) + (β - 1) by ring,
      Real.rpow_add hz, Real.rpow_natCast]
    field_simp [(Real.Gamma_pos_of_pos hβ).ne',
      (Real.Gamma_pos_of_pos (show 0 < β + (k : ℝ) by positivity)).ne']
  · simp [gammaDensity, hz]

/-- The Laguerre weight is the normalized reverse link at the packed configuration. -/
theorem laguerreWeight_eq_gammaLinkDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x : CChamber n) :
    vandermonde x.val ^ 2 * ∏ i, gammaDensity β (x.val i) =
      laguerreNormalizer n β * gammaLinkDensity β (ensembleStaircase n) x := by
  let r (i : Fin n) := Real.Gamma (β + (i : ℝ)) / Real.Gamma β
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    gammaDensity ((i : ℝ) + β) (x.val j)
  have hm : Matrix.diagonal r * G =
      (Matrix.vandermonde x.val).transpose *
        Matrix.diagonal (fun j => gammaDensity β (x.val j)) := by
    ext i j
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, G, r, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply, add_comm β] using
      gammaDensity_add_nat_mul_ratio hβ i.val (x.val j)
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose] at hd
  change (∏ i, r i) * G.det = vandermonde x.val * ∏ i, gammaDensity β (x.val i) at hd
  have hv := discrete_vandermonde_ne_zero (ensembleStaircase n)
  change vandermonde x.val ^ 2 * _ =
    (vandermonde (dReal (ensembleStaircase n)) * ∏ i, r i) *
      (vandermonde x.val / vandermonde (dReal (ensembleStaircase n)) * G.det)
  field_simp [hv]
  linear_combination -vandermonde x.val * hd

theorem laguerreUnnormalized_eq_smul_gammaLink (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    laguerreUnnormalized n β = ENNReal.ofReal (laguerreNormalizer n β) •
      gammaLink n β (ensembleStaircase n) := by
  change (chamberVolume n).withDensity _ =
    ENNReal.ofReal (laguerreNormalizer n β) • (chamberVolume n).withDensity _
  rw [← withDensity_smul _ (measurable_gammaLinkDensity β (ensembleStaircase n)).ennreal_ofReal]
  congr 1
  funext x
  rw [laguerreWeight_eq_gammaLinkDensity hβ x,
    ENNReal.ofReal_mul (laguerreNormalizer_pos n hβ).le]
  rfl

theorem laguerreUnnormalized_mass (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    laguerreUnnormalized n β univ = ENNReal.ofReal (laguerreNormalizer n β) := by
  let := gammaLink_isMarkovKernel n hβ
  rw [laguerreUnnormalized_eq_smul_gammaLink n hβ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]

theorem laguerreUnnormalized_mass_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < laguerreUnnormalized n β univ ∧ laguerreUnnormalized n β univ < ∞ := by
  rw [laguerreUnnormalized_mass n hβ]
  exact ⟨ENNReal.ofReal_pos.mpr (laguerreNormalizer_pos n hβ), ENNReal.ofReal_lt_top⟩

theorem laguerre_isProbabilityMeasure (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (laguerre n β) := by
  refine ⟨?_⟩
  change ((laguerreUnnormalized n β univ)⁻¹ • laguerreUnnormalized n β) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (laguerreUnnormalized_mass_pos n hβ).1.ne'
    (laguerreUnnormalized_mass_pos n hβ).2.ne

def meixnerRowFactor (β σ : ℝ) (i : ℕ) : ℝ :=
  Real.Gamma (β + (i : ℝ)) / Real.Gamma β * (1 + σ) ^ i

theorem meixnerRowFactor_pos {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (i : ℕ) :
    0 < meixnerRowFactor β σ i := by
  apply mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ))
  exact pow_pos (by positivity) _

private theorem negativeBinomialMass_add_nat_mul_factor {β σ : ℝ}
    (hβ : 0 < β) (hσ : 0 ≤ σ) (i m : ℕ) :
    meixnerRowFactor β σ i * negativeBinomialMass (β + (i : ℝ)) σ m =
      (ascPochhammer ℝ i).eval (β + (m : ℝ)) * negativeBinomialMass β σ m := by
  rw [← gamma_ratio_eq_eval_ascPochhammer (show 0 < β + (m : ℝ) by positivity)]
  have hbase : 0 < 1 + σ := by positivity
  have hpow : (1 + σ) ^ (β + (i : ℝ) + (m : ℝ)) =
      (1 + σ) ^ (β + (m : ℝ)) * (1 + σ) ^ i := by
    rw [show β + (i : ℝ) + (m : ℝ) = (β + (m : ℝ)) + (i : ℝ) by ring,
      Real.rpow_add hbase, Real.rpow_natCast]
  simp only [meixnerRowFactor, negativeBinomialMass]
  rw [hpow, show β + (i : ℝ) + (m : ℝ) = β + (m : ℝ) + (i : ℝ) by ring]
  field_simp [(Real.Gamma_pos_of_pos hβ).ne',
    (Real.Gamma_pos_of_pos (show 0 < β + (i : ℝ) by positivity)).ne',
    (Real.Gamma_pos_of_pos (show 0 < β + (m : ℝ) by positivity)).ne',
    (Real.rpow_pos_of_pos hbase (β + (m : ℝ))).ne', (pow_pos hbase i).ne']

def shiftedNBMinor (n : ℕ) (β σ : ℝ) (y : DChamber n) : ℝ :=
  (Matrix.of fun i j : Fin n => negativeBinomialMass (β + (i : ℝ)) σ (y.val j)).det

theorem shiftedNBMinor_factor {n : ℕ} {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (y : DChamber n) :
    (∏ i : Fin n, meixnerRowFactor β σ i.val) * shiftedNBMinor n β σ y =
      vandermonde (dReal y) * ∏ j, negativeBinomialMass β σ (y.val j) := by
  let v : Fin n → ℝ := fun j => (y.val j : ℝ) + β
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (ascPochhammer ℝ i.val).eval (v j)
  have hm : Matrix.diagonal (fun i : Fin n => meixnerRowFactor β σ i.val) *
      (Matrix.of fun i j : Fin n => negativeBinomialMass (β + (i : ℝ)) σ (y.val j)) =
      P * Matrix.diagonal (fun j => negativeBinomialMass β σ (y.val j)) := by
    ext i j
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, P, v,
      add_comm β] using negativeBinomialMass_add_nat_mul_factor hβ hσ i.val (y.val j)
  have hP : P.det = vandermonde (dReal y) := by
    change (Matrix.of fun i j : Fin n => (ascPochhammer ℝ j.val).eval (v i)).transpose.det = _
    rw [Matrix.det_transpose,
      ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
        (fun i : Fin n => ascPochhammer ℝ i.val)
        (fun i => ascPochhammer_natDegree ℝ i.val)
        (fun i => monic_ascPochhammer ℝ i.val)]
    exact Matrix.det_vandermonde_add (dReal y) β
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_mul, Matrix.det_diagonal, hP, shiftedNBMinor] using hd

def meixnerNormalizer (n : ℕ) (β σ : ℝ) : ℝ :=
  (∏ i : Fin n, meixnerRowFactor β σ i.val) * σ ^ degree n *
    vandermonde (dReal (ensembleStaircase n))

theorem meixnerNormalizer_pos (n : ℕ) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    0 < meixnerNormalizer n β σ := by
  exact mul_pos (mul_pos (Finset.prod_pos fun i _ => meixnerRowFactor_pos hβ hσ.le i.val)
    (pow_pos hσ _)) (discrete_vandermonde_pos _)

private theorem shiftedNBMoment_det (n : ℕ) (β σ : ℝ) :
    (Matrix.of fun i j : Fin n =>
      (ascPochhammer ℝ j.val).eval (β + (i : ℝ)) * σ ^ j.val).det =
      σ ^ degree n * vandermonde (dReal (ensembleStaircase n)) := by
  let v : Fin n → ℝ := fun i => (i : ℝ) + β
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (ascPochhammer ℝ j.val).eval (v i)
  have hA : A.det = vandermonde (dReal (ensembleStaircase n)) := by
    rw [show A = Matrix.of (fun i j : Fin n => (ascPochhammer ℝ j.val).eval (v i)) from rfl,
      ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
        (fun j : Fin n => ascPochhammer ℝ j.val)
        (fun j => ascPochhammer_natDegree ℝ j.val)
        (fun j => monic_ascPochhammer ℝ j.val)]
    exact Matrix.det_vandermonde_add (dReal (ensembleStaircase n)) β
  have hM : (Matrix.of fun i j : Fin n =>
      (ascPochhammer ℝ j.val).eval (β + (i : ℝ)) * σ ^ j.val) =
      A * Matrix.diagonal (fun j : Fin n => σ ^ j.val) := by
    ext i j
    simp [Matrix.mul_diagonal, A, v, add_comm]
  have hsum : (∑ i : Fin n, i.val) = degree n := by
    rw [degree_eq, ← Finset.sum_range_id]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, hA,
    Finset.prod_pow_eq_pow_sum, hsum, mul_comm]

/-- The finite Meixner partition function, obtained from countable Cauchy--Binet. -/
theorem hasSum_meixnerWeight {n : ℕ} {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    HasSum (fun y : DChamber n => vandermonde (dReal y) ^ 2 *
      ∏ i, negativeBinomialMass β σ (y.val i)) (meixnerNormalizer n β σ) := by
  let R : ℝ := ∏ i : Fin n, meixnerRowFactor β σ i.val
  have hR : 0 < R := Finset.prod_pos fun i _ => meixnerRowFactor_pos hβ hσ.le i.val
  have hterm (y : DChamber n) :
      R * (shiftedNBMinor n β σ y * vandermonde (dReal y)) =
      vandermonde (dReal y) ^ 2 * ∏ i, negativeBinomialMass β σ (y.val i) := by
    rw [← mul_assoc, shiftedNBMinor_factor hβ hσ.le]
    ring
  have hcb := DetStructures.KM.CountableCauchyBinet.determinant_comp
    (fun (i : Fin n) m => negativeBinomialMass (β + (i : ℝ)) σ m)
    (fun m (j : Fin n) => (m.descFactorial j.val : ℝ))
    (Matrix.of fun i j : Fin n => (ascPochhammer ℝ j.val).eval (β + (i : ℝ)) * σ ^ j.val)
    (fun i j => hasSum_negativeBinomialMass_mul_descFactorial (by positivity) hσ.le j.val)
    (fun y => by
      rw [det_ordered_descFactorial]
      change 0 ≤ shiftedNBMinor n β σ y * vandermonde (dReal y)
      apply nonneg_of_mul_nonneg_right (a := R)
      · rw [hterm]
        exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ =>
          negativeBinomialMass_nonneg hβ hσ.le _)
      · exact hR)
  change HasSum (fun y : DChamber n => shiftedNBMinor n β σ y *
    (Matrix.of fun i j : Fin n => ((y.val i).descFactorial j.val : ℝ)).det) _ at hcb
  simp_rw [det_ordered_descFactorial] at hcb
  rw [shiftedNBMoment_det] at hcb
  convert hcb.mul_left R using 1
  · funext y
    exact (hterm y).symm
  · simp only [meixnerNormalizer, R, mul_assoc]

theorem meixnerUnnormalized_mass (n : ℕ) {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) :
    meixnerUnnormalized n β σ univ = ENNReal.ofReal (meixnerNormalizer n β σ) := by
  have hσ' : 0 < (σ : ℝ) := hσ
  have hs := hasSum_meixnerWeight (n := n) hβ hσ'
  change (Measure.count.withDensity (fun y : DChamber n => ENNReal.ofReal
    (vandermonde (dReal y) ^ 2 * ∏ i, negativeBinomialMass β σ (y.val i)))) univ = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun i _ => negativeBinomialMass_nonneg hβ σ.coe_nonneg _))
        hs.summable, hs.tsum_eq]

theorem meixnerUnnormalized_mass_pos (n : ℕ) {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) :
    0 < meixnerUnnormalized n β σ univ ∧ meixnerUnnormalized n β σ univ < ∞ := by
  rw [meixnerUnnormalized_mass n hβ hσ]
  exact ⟨ENNReal.ofReal_pos.mpr (meixnerNormalizer_pos n hβ hσ), ENNReal.ofReal_lt_top⟩

theorem meixner_isProbabilityMeasure (n : ℕ) {β : ℝ} {σ : ℝ≥0}
    (hβ : 0 < β) (hσ : 0 < σ) : IsProbabilityMeasure (meixner n β σ) := by
  refine ⟨?_⟩
  change ((meixnerUnnormalized n β σ univ)⁻¹ • meixnerUnnormalized n β σ) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (meixnerUnnormalized_mass_pos n hβ hσ).1.ne'
    (meixnerUnnormalized_mass_pos n hβ hσ).2.ne

end

end LeanGateway
