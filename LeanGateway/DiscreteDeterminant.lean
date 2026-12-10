module

public import LeanGateway.PascalPositivity
public import LeanGateway.DiscreteScalar
public import DetStructures.Intertwining.CauchyBinet

@[expose] public section

namespace LeanGateway

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The ordered minor of a scalar transition matrix. -/
def orderedDiscreteMinor {n : ℕ} (p : ℕ → ℕ → ℝ) (x y : DChamber n) : ℝ :=
  (Matrix.of fun i j : Fin n => p (x.val i) (y.val j)).det

/-- A determinant weighted by a positive eigenfunction and its eigenvalue. -/
def weightedDiscreteDensity {n : ℕ} (p : ℕ → ℕ → ℝ)
    (h : DChamber n → ℝ) (ℓ : ℝ) (x y : DChamber n) : ℝ :=
  ℓ⁻¹ * h y / h x * orderedDiscreteMinor p x y

/-- Counting-measure kernels attached to real densities on the discrete chamber. -/
def countDensityKernel {n : ℕ} (f : DChamber n → DChamber n → ℝ) :
    Kernel (DChamber n) (DChamber n) :=
  Kernel.ofFunOfCountable fun x =>
    (Measure.count : Measure (DChamber n)).withDensity (fun y => ENNReal.ofReal (f x y))

@[simp] theorem countDensityKernel_singleton {n : ℕ}
    (f : DChamber n → DChamber n → ℝ) (x y : DChamber n) :
    countDensityKernel f x {y} = ENNReal.ofReal (f x y) := by
  change (Measure.count.withDensity (fun y => ENNReal.ofReal (f x y))) {y} = _
  rw [withDensity_apply _ (measurableSet_singleton y)]
  simp

@[simp] theorem discreteAffine_singleton {n : ℕ} (β : ℝ) (u d : ℝ≥0)
    (x y : DChamber n) :
    discreteAffine n β u d x {y} = ENNReal.ofReal (discreteAffineDensity β u d x y) :=
  countDensityKernel_singleton (discreteAffineDensity β u d) x y

/-- Composition of actual counting-density kernels is the nonnegative convolution. -/
theorem countDensityKernel_comp {n : ℕ}
    (f g r : DChamber n → DChamber n → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hg : ∀ x y, 0 ≤ g x y)
    (hcomp : ∀ x z, HasSum (fun y => f x y * g y z) (r x z)) :
    countDensityKernel g ∘ₖ countDensityKernel f = countDensityKernel r := by
  apply Kernel.ext
  intro x
  apply Measure.ext_of_singleton
  intro z
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton z)]
  simp only [countDensityKernel_singleton]
  change (∫⁻ y, ENNReal.ofReal (g y z)
    ∂(Measure.count.withDensity (fun y => ENNReal.ofReal (f x y)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count]
  simp only [Pi.mul_apply]
  simp_rw [← ENNReal.ofReal_mul (hf x _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf x y) (hg y z))
    (hcomp x z).summable, (hcomp x z).tsum_eq]

/-- Row normalization gives the probability-kernel structure, without changing its density. -/
theorem countDensityKernel_isMarkov {n : ℕ}
    (f : DChamber n → DChamber n → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (hrow : ∀ x, HasSum (f x) 1) : IsMarkovKernel (countDensityKernel f) where
  isProbabilityMeasure x := ⟨by
    change (Measure.count.withDensity (fun y => ENNReal.ofReal (f x y))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg (hf x) (hrow x).summable, (hrow x).tsum_eq]
    exact ENNReal.ofReal_one⟩

/-- Ordered discrete Cauchy–Binet, with exactly the scalar entrywise composition data. -/
theorem hasSum_orderedDiscreteMinor_comp {n : ℕ} (p q r : ℕ → ℕ → ℝ)
    (x z : DChamber n)
    (hentry : ∀ a b, HasSum (fun k => p a k * q k b) (r a b))
    (hnonneg : ∀ y : DChamber n,
      0 ≤ orderedDiscreteMinor p x y * orderedDiscreteMinor q y z) :
    HasSum (fun y : DChamber n => orderedDiscreteMinor p x y * orderedDiscreteMinor q y z)
      (orderedDiscreteMinor r x z) := by
  exact DetStructures.KM.CountableCauchyBinet.determinant_comp
    (fun i k => p (x.val i) k) (fun k j => q k (z.val j))
    (Matrix.of fun i j => r (x.val i) (z.val j))
    (fun i j => hentry _ _) hnonneg

 theorem weightedDiscreteDensity_nonneg {n : ℕ} (p : ℕ → ℕ → ℝ)
    (h : DChamber n → ℝ) (ℓ : ℝ) (hh : ∀ x, 0 < h x) (hℓ : 0 ≤ ℓ)
    (hp : ∀ x y : DChamber n, 0 ≤ orderedDiscreteMinor p x y) (x y : DChamber n) :
    0 ≤ weightedDiscreteDensity p h ℓ x y := by
  unfold weightedDiscreteDensity
  exact mul_nonneg (div_nonneg (mul_nonneg (inv_nonneg.mpr hℓ) (hh y).le) (hh x).le) (hp x y)

/-- Eigenfunction weights cancel at every intermediate site in ordered Cauchy–Binet. -/
theorem hasSum_weightedDiscreteDensity_comp {n : ℕ} (p q r : ℕ → ℕ → ℝ)
    (h : DChamber n → ℝ) (ℓ μ : ℝ) (hh : ∀ x, h x ≠ 0)
    (hentry : ∀ a b, HasSum (fun k => p a k * q k b) (r a b))
    (hnonneg : ∀ x y z : DChamber n,
      0 ≤ orderedDiscreteMinor p x y * orderedDiscreteMinor q y z)
    (x z : DChamber n) :
    HasSum (fun y => weightedDiscreteDensity p h ℓ x y * weightedDiscreteDensity q h μ y z)
      (weightedDiscreteDensity r h (μ * ℓ) x z) := by
  have hs := (hasSum_orderedDiscreteMinor_comp p q r x z hentry (hnonneg x · z)).mul_left
    ((μ * ℓ)⁻¹ * h z / h x)
  convert hs using 1
  · funext y
    unfold weightedDiscreteDensity
    rw [mul_inv_rev]
    field_simp [hh x, hh y]
  · rfl

/-- A Vandermonde eigenrelation normalizes its weighted determinant. -/
theorem hasSum_weightedDiscreteDensity {n : ℕ} (p : ℕ → ℕ → ℝ)
    (h : DChamber n → ℝ) (ℓ : ℝ) (hh : ∀ x, h x ≠ 0) (hℓ : ℓ ≠ 0)
    (heigen : ∀ x, HasSum (fun y => orderedDiscreteMinor p x y * h y) (ℓ * h x))
    (x : DChamber n) : HasSum (weightedDiscreteDensity p h ℓ x) 1 := by
  have hs := (heigen x).mul_left (ℓ⁻¹ / h x)
  convert hs using 1
  · funext y
    unfold weightedDiscreteDensity
    ring
  · field_simp [hℓ, hh x]

/-- Falling-factorial evaluations give the discrete Vandermonde. -/
theorem det_ordered_descFactorial {n : ℕ} (y : DChamber n) :
    (Matrix.of fun i j : Fin n => ((y.val i).descFactorial j.val : ℝ)).det =
      vandermonde (dReal y) := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (dReal y)
    (fun j : Fin n => descPochhammer ℝ j.val)
    (fun j => by simp) (fun j => monic_descPochhammer ℝ j.val)
  simpa only [descPochhammer_eval_eq_descFactorial, dReal, vandermonde] using h.symm

/-- Positivity of the ordered discrete Vandermonde, also in dimension zero. -/
theorem discrete_vandermonde_pos {n : ℕ} (x : DChamber n) :
    0 < vandermonde (dReal x) := by
  rw [vandermonde, Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    sub_pos.mpr (dReal_strictMono x (Finset.mem_Ioi.mp hj))

/-- The determinant of polynomial moments only depends on their leading coefficients. -/
theorem det_polynomialMoments {n : ℕ} (P : ℕ → Polynomial ℝ) (u : ℝ)
    (hdegree : ∀ r, (P r).natDegree ≤ r) (hcoeff : ∀ r, (P r).coeff r = u ^ r)
    (x : DChamber n) :
    (Matrix.of fun i j : Fin n => (P j.val).eval (x.val i : ℝ)).det =
      u ^ degree n * vandermonde (dReal x) := by
  change (Matrix.of fun i j : Fin n => (P j.val).eval (dReal x i)).det = _
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials
    (dReal x) (fun j : Fin n => P j.val) (fun j => hdegree j.val), Matrix.det_mul,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular
      (fun j : Fin n => P j.val) (fun j => hdegree j.val))]
  simp only [Matrix.of_apply, hcoeff]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : (∑ i : Fin n, i.val) = degree n := by
    rw [degree_eq, ← Finset.sum_range_id]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
  rw [hs]
  exact mul_comm _ _

/-- Factorial moment polynomials produce the eigen-Vandermonde relation by Cauchy–Binet. -/
theorem hasSum_orderedDiscreteMinor_mul_vandermonde_of_moments {n : ℕ}
    (p : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ) (u : ℝ)
    (hdegree : ∀ r, (P r).natDegree ≤ r) (hcoeff : ∀ r, (P r).coeff r = u ^ r)
    (hmoment : ∀ a r, HasSum (fun b => p a b * (b.descFactorial r : ℝ)) ((P r).eval (a : ℝ)))
    (hp : ∀ x y : DChamber n, 0 ≤ orderedDiscreteMinor p x y) (x : DChamber n) :
    HasSum (fun y => orderedDiscreteMinor p x y * vandermonde (dReal y))
      (u ^ degree n * vandermonde (dReal x)) := by
  have hs := DetStructures.KM.CountableCauchyBinet.determinant_comp
    (fun i k => p (x.val i) k) (fun (k : ℕ) (j : Fin n) => (k.descFactorial j.val : ℝ))
    (Matrix.of fun i j : Fin n => (P j.val).eval (x.val i : ℝ))
    (fun i j => hmoment (x.val i) j.val)
    (fun y => by
      change 0 ≤ orderedDiscreteMinor p x y *
        (Matrix.of fun i j : Fin n => ((y.val i).descFactorial j.val : ℝ)).det
      rw [det_ordered_descFactorial]
      exact mul_nonneg (hp x y) (discrete_vandermonde_pos y).le)
  simpa only [det_ordered_descFactorial, det_polynomialMoments P u hdegree hcoeff,
    orderedDiscreteMinor] using hs

/-- The gateway density is the weighted determinant with its Vandermonde eigenvalue. -/
theorem discreteAffineDensity_eq_weighted {n : ℕ} (β : ℝ) (u d : ℝ≥0) :
    discreteAffineDensity (n := n) β u d =
      weightedDiscreteDensity (affineDiscreteMass β u d)
        (fun x => vandermonde (dReal x)) ((u : ℝ) ^ degree n) := rfl

/-- The ordered affine determinants obey their composition law. -/
theorem hasSum_discreteAffineDensity_comp {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u₁ d₁ u₂ d₂ : ℝ≥0) (h₁ : (u₁ : ℝ) ≤ 1 + (d₁ : ℝ))
    (h₂ : (u₂ : ℝ) ≤ 1 + (d₂ : ℝ)) (x z : DChamber n) :
    HasSum (fun y => discreteAffineDensity β u₁ d₁ x y * discreteAffineDensity β u₂ d₂ y z)
      (discreteAffineDensity β (u₂ * u₁) (d₂ + u₂ * d₁) x z) := by
  have hentry (a b : ℕ) : HasSum
      (fun k => affineDiscreteMass β u₁ d₁ a k * affineDiscreteMass β u₂ d₂ k b)
      (affineDiscreteMass β (u₂ * u₁) (d₂ + u₂ * d₁) a b) := by
    have hs := (summable_affineDiscreteMass_comp hβ u₁ d₁ u₂ d₂ h₁ h₂ a).comp_injective
      (show Function.Injective (fun k : ℕ => (k, b)) from fun i j h => congrArg Prod.fst h)
    exact affineDiscreteMass_comp hβ u₁ d₁ u₂ d₂ h₁ h₂ a b ▸ hs.hasSum
  have hm := hasSum_weightedDiscreteDensity_comp
    (affineDiscreteMass β u₁ d₁) (affineDiscreteMass β u₂ d₂)
    (affineDiscreteMass β (u₂ * u₁) (d₂ + u₂ * d₁))
    (fun x : DChamber n => vandermonde (dReal x))
    ((u₁ : ℝ) ^ degree n) ((u₂ : ℝ) ^ degree n) discrete_vandermonde_ne_zero hentry
    (fun x y z => mul_nonneg
      (affineDiscreteMass_totallyNonneg hβ u₁ d₁ h₁ x.property y.property)
      (affineDiscreteMass_totallyNonneg hβ u₂ d₂ h₂ y.property z.property)) x z
  simpa only [discreteAffineDensity_eq_weighted, NNReal.coe_mul, mul_pow] using hm

/-- Composition of the exact Mathlib kernels, including the counting measure and `ofReal`. -/
theorem discreteAffine_comp {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u₁ d₁ u₂ d₂ : ℝ≥0) (h₁ : (u₁ : ℝ) ≤ 1 + (d₁ : ℝ))
    (h₂ : (u₂ : ℝ) ≤ 1 + (d₂ : ℝ)) :
    discreteAffine n β u₂ d₂ ∘ₖ discreteAffine n β u₁ d₁ =
      discreteAffine n β (u₂ * u₁) (d₂ + u₂ * d₁) := by
  exact countDensityKernel_comp _ _ _
    (discreteAffineDensity_nonneg hβ u₁ d₁ h₁)
    (discreteAffineDensity_nonneg hβ u₂ d₂ h₂)
    (hasSum_discreteAffineDensity_comp hβ u₁ d₁ u₂ d₂ h₁ h₂)

private theorem descPochhammer_coeff_self (r : ℕ) :
    (descPochhammer ℝ r).coeff r = 1 := by
  have hc := Polynomial.coeff_natDegree (p := descPochhammer ℝ r)
  simpa only [descPochhammer_natDegree, (monic_descPochhammer ℝ r).leadingCoeff] using hc

/-- Binomial thinning maps degree-`r` polynomials to degree at most `r`,
scaling their top coefficient by `p ^ r`. -/
theorem exists_polynomial_binomial_transform (p : ℝ)
    (hbin : ∀ a r : ℕ, (∑ k ∈ Finset.range (a + 1),
      binomialMass p a k * (k.descFactorial r : ℝ)) = (a.descFactorial r : ℝ) * p ^ r)
    (r : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ r) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ r ∧ Q.coeff r = P.coeff r * p ^ r ∧
      ∀ a : ℕ, Q.eval (a : ℝ) =
        ∑ k ∈ Finset.range (a + 1), binomialMass p a k * P.eval (k : ℝ) := by
  induction r generalizing P with
  | zero =>
    refine ⟨P, hP, by simp, ?_⟩
    intro a
    rw [Polynomial.eq_C_of_natDegree_le_zero hP]
    simp only [Polynomial.eval_C, ← Finset.sum_mul, sum_binomialMass, one_mul]
  | succ r ih =>
    let R := P - Polynomial.C (P.coeff (r + 1)) * descPochhammer ℝ (r + 1)
    have hR : R.natDegree ≤ r := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmr : m = r + 1
      · subst m
        rw [descPochhammer_coeff_self, mul_one, sub_self]
      · have hlt : r + 1 < m := by omega
        have hpz : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hlt)
        have hdz : (descPochhammer ℝ (r + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hlt)
        rw [hpz, hdz, mul_zero, sub_zero]
    obtain ⟨Q, hQ, hcQ, heQ⟩ := ih R hR
    let S := Q + Polynomial.C (P.coeff (r + 1) * p ^ (r + 1)) * descPochhammer ℝ (r + 1)
    refine ⟨S, ?_, ?_, ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (hQ.trans (Nat.le_succ r)) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    · simp only [S, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (Nat.lt_succ_self r)),
        descPochhammer_coeff_self, mul_one, zero_add]
    · intro a
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        descPochhammer_eval_eq_descFactorial]
      rw [heQ]
      calc
        _ = (∑ k ∈ Finset.range (a + 1), binomialMass p a k * R.eval (k : ℝ)) +
            P.coeff (r + 1) * (∑ k ∈ Finset.range (a + 1),
              binomialMass p a k * (k.descFactorial (r + 1) : ℝ)) := by rw [hbin]; ring
        _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            descPochhammer_eval_eq_descFactorial]
          ring

/-- Conditional factorial moments for a shifted negative-binomial row. -/
def shiftedNBMomentPolynomial (β d : ℝ) (r : ℕ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (r + 1), Polynomial.C ((r.choose l : ℝ) * d ^ (r - l)) *
    (descPochhammer ℝ l * (ascPochhammer ℝ (r - l)).comp (Polynomial.X + Polynomial.C β))

private theorem shiftedNBMomentPolynomial_term_natDegree (β : ℝ) {r l : ℕ} (hl : l ≤ r) :
    (descPochhammer ℝ l * (ascPochhammer ℝ (r - l)).comp
      (Polynomial.X + Polynomial.C β)).natDegree = r := by
  have hmon := (monic_ascPochhammer ℝ (r - l)).comp (Polynomial.monic_X_add_C β) (by simp)
  rw [Polynomial.natDegree_mul (monic_descPochhammer ℝ l).ne_zero hmon.ne_zero,
    descPochhammer_natDegree, Polynomial.natDegree_comp,
    ascPochhammer_natDegree]
  simp [Nat.add_sub_of_le hl]

private theorem shiftedNBMomentPolynomial_term_monic (β : ℝ) (r l : ℕ) :
    (descPochhammer ℝ l * (ascPochhammer ℝ (r - l)).comp
      (Polynomial.X + Polynomial.C β)).Monic := by
  apply (monic_descPochhammer ℝ l).mul
  exact (monic_ascPochhammer ℝ (r - l)).comp (Polynomial.monic_X_add_C β) (by simp)

theorem shiftedNBMomentPolynomial_natDegree (β d : ℝ) (r : ℕ) :
    (shiftedNBMomentPolynomial β d r).natDegree ≤ r := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l hl
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (shiftedNBMomentPolynomial_term_natDegree β (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).le

@[simp] theorem shiftedNBMomentPolynomial_coeff (β d : ℝ) (r : ℕ) :
    (shiftedNBMomentPolynomial β d r).coeff r = (1 + d) ^ r := by
  unfold shiftedNBMomentPolynomial
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  have hterm (l : ℕ) (hl : l ∈ Finset.range (r + 1)) :
      (descPochhammer ℝ l * (ascPochhammer ℝ (r - l)).comp
        (Polynomial.X + Polynomial.C β)).coeff r = 1 := by
    have hc := Polynomial.coeff_natDegree (p := descPochhammer ℝ l *
      (ascPochhammer ℝ (r - l)).comp (Polynomial.X + Polynomial.C β))
    simpa only [shiftedNBMomentPolynomial_term_natDegree β
      (Nat.le_of_lt_succ (Finset.mem_range.mp hl)),
      (shiftedNBMomentPolynomial_term_monic β r l).leadingCoeff] using hc
  calc
    _ = ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * d ^ (r - l) :=
      Finset.sum_congr rfl (fun l hl => by rw [hterm l hl, mul_one])
    _ = _ := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [one_pow]
      ring

@[simp] theorem shiftedNBMomentPolynomial_eval_nat (β d : ℝ) (r k : ℕ) :
    (shiftedNBMomentPolynomial β d r).eval (k : ℝ) =
      ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * (k.descFactorial l : ℝ) *
        (ascPochhammer ℝ (r - l)).eval (β + (k : ℝ)) * d ^ (r - l) := by
  unfold shiftedNBMomentPolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    descPochhammer_eval_eq_descFactorial]
  apply Finset.sum_congr rfl
  intro l hl
  rw [add_comm (k : ℝ) β]
  ring

/-- Polynomial factorial moments of the exact affine scalar law have leading coefficient `u^r`. -/
theorem exists_affineDiscreteMomentPolynomials {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0) :
    ∃ P : ℕ → Polynomial ℝ, (∀ r, (P r).natDegree ≤ r) ∧
      (∀ r, (P r).coeff r = (u : ℝ) ^ r) ∧
      ∀ a r : ℕ, HasSum (fun b => affineDiscreteMass β u d a b * (b.descFactorial r : ℝ))
        ((P r).eval (a : ℝ)) := by
  have hpoly (r : ℕ) : ∃ Q : Polynomial ℝ, Q.natDegree ≤ r ∧
      Q.coeff r = (u : ℝ) ^ r ∧
      ∀ a : ℕ, HasSum (fun b => affineDiscreteMass β u d a b * (b.descFactorial r : ℝ))
        (Q.eval (a : ℝ)) := by
    obtain ⟨Q, hQ, hcQ, heQ⟩ := exists_polynomial_binomial_transform
      ((u : ℝ) / (1 + (d : ℝ)))
      (sum_binomialMass_mul_descFactorial _) r (shiftedNBMomentPolynomial β d r)
      (shiftedNBMomentPolynomial_natDegree β d r)
    refine ⟨Q, hQ, ?_, ?_⟩
    · rw [hcQ, shiftedNBMomentPolynomial_coeff, ← mul_pow]
      congr 1
      field_simp
    · intro a
      rw [heQ]
      simpa only [shiftedNBMomentPolynomial_eval_nat] using
        hasSum_affineDiscreteMass_mul_descFactorial hβ u d a r
  choose P hdegree hcoeff hmoment using hpoly
  exact ⟨P, hdegree, hcoeff, fun a r => hmoment r a⟩

/-- The affine determinant has the Vandermonde eigenvalue used in its definition. -/
theorem hasSum_affineDiscreteMinor_mul_vandermonde {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : (u : ℝ) ≤ 1 + (d : ℝ)) (x : DChamber n) :
    HasSum (fun y => orderedDiscreteMinor (affineDiscreteMass β u d) x y * vandermonde (dReal y))
      ((u : ℝ) ^ degree n * vandermonde (dReal x)) := by
  obtain ⟨P, hdegree, hcoeff, hmoment⟩ := exists_affineDiscreteMomentPolynomials hβ u d
  exact hasSum_orderedDiscreteMinor_mul_vandermonde_of_moments _ P u hdegree hcoeff hmoment
    (fun x y => affineDiscreteMass_totallyNonneg hβ u d hu x.property y.property) x

/-- Row normalization of the exact determinant density in every dimension. -/
theorem hasSum_discreteAffineDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : 0 < u) (hbound : (u : ℝ) ≤ 1 + (d : ℝ)) (x : DChamber n) :
    HasSum (discreteAffineDensity β u d x) 1 := by
  rw [discreteAffineDensity_eq_weighted]
  exact hasSum_weightedDiscreteDensity _ _ _ discrete_vandermonde_ne_zero
    (pow_ne_zero _ (show (u : ℝ) ≠ 0 from (show (0 : ℝ) < u from hu).ne'))
    (hasSum_affineDiscreteMinor_mul_vandermonde hβ u d hbound) x

/-- The determinant construction is a Markov kernel for every admissible positive `u`. -/
theorem discreteAffine_isMarkovKernel {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : 0 < u) (hbound : (u : ℝ) ≤ 1 + (d : ℝ)) :
    IsMarkovKernel (discreteAffine n β u d) :=
  countDensityKernel_isMarkov _ (discreteAffineDensity_nonneg hβ u d hbound)
    (hasSum_discreteAffineDensity hβ u d hu hbound)

end
end LeanGateway
