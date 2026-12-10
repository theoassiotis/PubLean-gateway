module

public import LeanGateway.PoissonAlgebra
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace LeanGateway

open Polynomial Finset Matrix

/-- Descartes' bound in terms of the number of nonzero monomials. -/
theorem signVariations_lt_support_card (p : ℝ[X]) (hp : p ≠ 0) :
    p.signVariations < p.support.card := by
  induction h : p.support.card using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases he : p.eraseLead = 0
    · have hc := Polynomial.card_support_eq_one_of_eraseLead_eq_zero hp he
      have hs := Polynomial.signVariations_eq_eraseLead_add_ite hp
      simp only [he, signVariations_zero, leadingCoeff_zero, sign_zero, neg_zero] at hs
      have hn := leadingCoeff_ne_zero.mpr hp
      have hsign : SignType.sign p.leadingCoeff ≠ 0 := by simpa using hn
      simp only [hsign, ↓reduceIte, add_zero] at hs
      omega
    · have hc := Polynomial.eraseLead_support_card_lt hp
      have hi := ih p.eraseLead.support.card (h ▸ hc) p.eraseLead he rfl
      have hs := Polynomial.signVariations_le_eraseLead_succ p
      have hcard := Polynomial.card_support_eraseLead_add_one hp
      omega

/-- A nonzero sparse polynomial cannot vanish at as many distinct positive points
as it has nonzero monomials. -/
theorem positive_roots_card_lt_support_card (p : ℝ[X]) (hp : p ≠ 0)
    {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hpos : ∀ i, 0 < x i) (hroot : ∀ i, p.eval (x i) = 0) :
    n < p.support.card := by
  classical
  have hm : (univ.image x : Finset ℝ) ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    simp only [Multiset.mem_toFinset, Multiset.mem_filter]
    exact ⟨(Polynomial.mem_roots hp).mpr (hroot i), hpos i⟩
  have hc : n ≤ p.roots.countP (0 < ·) := by
    calc
      n = (univ.image x : Finset ℝ).card := by simp [Finset.card_image_of_injective _ hx]
      _ ≤ (p.roots.filter (0 < ·)).toFinset.card := Finset.card_le_card hm
      _ ≤ (p.roots.filter (0 < ·)).card := Multiset.toFinset_card_le _
      _ = p.roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm
  exact lt_of_le_of_lt (hc.trans (Polynomial.roots_countP_pos_le_signVariations p))
    (signVariations_lt_support_card p hp)

/-- A generalized monomial evaluation determinant is nonsingular at distinct
strictly positive points, for distinct exponents. -/
theorem generalizedVandermonde_det_ne_zero {n : ℕ} {x : Fin n → ℝ}
    {y : Fin n → ℕ} (hx : Function.Injective x) (hpos : ∀ i, 0 < x i)
    (hy : Function.Injective y) :
    (Matrix.of (fun i j => x i ^ y j)).det ≠ 0 := by
  classical
  intro hd
  obtain ⟨c, hc, hzero⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hd
  let p : ℝ[X] := ∑ j : Fin n, Polynomial.monomial (y j) (c j)
  have hcoeff (j : Fin n) : p.coeff (y j) = c j := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hy.ne hkj]
    · simp
  have hp : p ≠ 0 := by
    intro hp
    apply hc
    funext j
    simpa [hp] using (hcoeff j).symm
  have hcard : p.support.card ≤ n := by
    have hs : p.support ⊆ univ.image y := by
      intro k hk
      by_contra hn
      have hne : ∀ j, y j ≠ k := by simpa using hn
      have hz : p.coeff k = 0 := by simp [p, Polynomial.coeff_monomial, hne]
      exact (Polynomial.mem_support_iff.mp hk) hz
    exact (Finset.card_le_card hs).trans (by simp [Finset.card_image_of_injective _ hy])
  have hroot (i : Fin n) : p.eval (x i) = 0 := by
    have hi := congrFun hzero i
    simpa [p, Polynomial.eval_finsetSum, Matrix.mulVec, dotProduct, mul_comm] using hi
  exact (not_lt_of_ge hcard) (positive_roots_card_lt_support_card p hp hx hpos hroot)

/-- The ordinary Vandermonde has positive determinant on a strict real chamber. -/
theorem vandermonde_pos_of_strictMono {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) : 0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- At powers of two, the generalized Vandermonde is an ordinary transposed
Vandermonde in the exponents. -/
theorem generalizedVandermonde_det_pos_pow_two {n : ℕ} {y : Fin n → ℕ}
    (hy : StrictMono y) :
    0 < (Matrix.of (fun i j : Fin n => ((2 : ℝ) ^ (i : ℕ)) ^ y j)).det := by
  have hm : (Matrix.of (fun i j : Fin n => ((2 : ℝ) ^ (i : ℕ)) ^ y j)) =
      (Matrix.vandermonde (fun j => (2 : ℝ) ^ y j)).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_mul]
    rw [Nat.mul_comm]
  rw [hm, Matrix.det_transpose]
  exact vandermonde_pos_of_strictMono fun i j hij => pow_lt_pow_right₀ (by norm_num) (hy hij)

/-- The generalized Vandermonde is strictly positive for positive strict nodes
and increasing natural exponents. -/
theorem generalizedVandermonde_det_pos {n : ℕ} {x : Fin n → ℝ}
    {y : Fin n → ℕ} (hx : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hy : StrictMono y) :
    0 < (Matrix.of (fun i j => x i ^ y j)).det := by
  let b : Fin n → ℝ := fun i => 2 ^ (i : ℕ)
  let z : ℝ → Fin n → ℝ := fun t i => (1 - t) * x i + t * b i
  let f : ℝ → ℝ := fun t => (Matrix.of (fun i j => z t i ^ y j)).det
  have hb : StrictMono b := fun i j hij => pow_lt_pow_right₀ (by norm_num) hij
  have hbpos (i : Fin n) : 0 < b i := pow_pos (by norm_num) _
  have hz (t : ℝ) (ht : t ∈ Set.Icc 0 1) : StrictMono (z t) ∧ ∀ i, 0 < z t i := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    constructor
    · intro i j hij
      dsimp [z]
      by_cases h : t = 0
      · simpa [h] using hx hij
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx.monotone hij.le) ht1)
          (mul_lt_mul_of_pos_left (hb hij) (lt_of_le_of_ne ht0 (Ne.symm h)))
    · intro i
      dsimp [z]
      by_cases h : t = 0
      · simpa [h] using hpos i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (hpos i).le)
          (mul_pos (lt_of_le_of_ne ht0 (Ne.symm h)) (hbpos i))
  have hf : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    dsimp [f, z]
    fun_prop
  have hne (t : ℝ) (ht : t ∈ Set.Icc 0 1) : f t ≠ 0 :=
    generalizedVandermonde_det_ne_zero (hz t ht).1.injective (hz t ht).2 hy.injective
  have hfone : 0 < f 1 := by
    simpa [f, z, b] using generalizedVandermonde_det_pos_pow_two hy
  have hfzero : f 0 = (Matrix.of (fun i j => x i ^ y j)).det := by simp [f, z]
  rw [← hfzero]
  by_contra h
  have hle : f 0 ≤ 0 := le_of_not_gt h
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hle, hfone.le⟩)
  exact hne t ht heq

/-- A continuous function nonnegative on positive strict configurations is
nonnegative throughout the closed nonnegative chamber. -/
theorem nonneg_of_nonneg_on_pos_strict {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f)
    (hstrict : ∀ w, StrictMono w → (∀ i, 0 < w i) → 0 ≤ f w)
    {x : Fin n → ℝ} (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i) : 0 ≤ f x := by
  let z : ℕ → Fin n → ℝ := fun k i => x i + (1 / ((k : ℝ) + 1)) * ((i : ℝ) + 1)
  have hzpos (k : ℕ) (i : Fin n) : 0 < z k i := by
    dsimp [z]
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    exact add_pos_of_nonneg_of_pos (hpos i) (mul_pos (by positivity) (by linarith))
  have hzmono (k : ℕ) : StrictMono (z k) := by
    intro i j hij
    dsimp [z]
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact add_lt_add_of_le_of_lt (hx hij.le) (mul_lt_mul_of_pos_left (show (i : ℝ) + 1 < (j : ℝ) + 1 by linarith) hk)
  have hzlim : Filter.Tendsto z Filter.atTop (nhds x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((i : ℝ) + 1)
    simpa [z] using tendsto_const_nhds.add hlim
  exact ge_of_tendsto' (hf.continuousAt.tendsto.comp hzlim) fun k =>
    hstrict (z k) (hzmono k) (hzpos k)


/-- Nonnegativity on the full closed nonnegative chamber, including collisions. -/
theorem generalizedVandermonde_det_nonneg {n : ℕ} {x : Fin n → ℝ}
    {y : Fin n → ℕ} (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i)
    (hy : StrictMono y) :
    0 ≤ (Matrix.of (fun i j => x i ^ y j)).det := by
  refine nonneg_of_nonneg_on_pos_strict
    (f := fun w : Fin n → ℝ => (Matrix.of fun i j => w i ^ y j).det) ?_ ?_ hx hpos
  · apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply i).pow _
  · intro w hw hwpos
    exact (generalizedVandermonde_det_pos hw hwpos hy).le

/-- The Jacobi–Trudi representative is positive on positive strict nodes. -/
theorem schurAt_pos {n : ℕ} {x : Fin n → ℝ} (y : DChamber n)
    (hx : StrictMono x) (hpos : ∀ i, 0 < x i) : 0 < schurAt x y := by
  have hv : 0 < vandermonde x := vandermonde_pos_of_strictMono hx
  have hd := generalizedVandermonde_det_pos hx hpos y.property
  rw [← schurAt_mul_vandermonde] at hd
  exact (mul_pos_iff_of_pos_right hv).mp hd

/-- Schur nonnegativity includes every collision and zero-coordinate face. -/
theorem schurAt_nonneg {n : ℕ} {x : Fin n → ℝ} (y : DChamber n)
    (hx : Monotone x) (hpos : ∀ i, 0 ≤ x i) : 0 ≤ schurAt x y := by
  exact nonneg_of_nonneg_on_pos_strict (continuous_schurAt y)
    (fun _ hw hwpos => (schurAt_pos y hw hwpos).le) hx hpos

/-- Explicit positive, collision-free approximations of a closed-chamber point. -/
noncomputable def positiveStrictApprox {n : ℕ} (x : CChamber n) (k : ℕ) : CChamber n :=
  ⟨fun i => x.val i + (1 / ((k : ℝ) + 1)) * ((i : ℝ) + 1), by
    constructor
    · intro i j hij
      apply add_le_add (x.property.1 hij)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    · intro i
      apply add_nonneg (x.property.2 i)
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
      positivity⟩

theorem collisionFree_positiveStrictApprox {n : ℕ} (x : CChamber n) (k : ℕ) :
    CollisionFree (positiveStrictApprox x k) := by
  intro i j hij
  change x.val i + (1 / ((k : ℝ) + 1)) * ((i : ℝ) + 1) <
    x.val j + (1 / ((k : ℝ) + 1)) * ((j : ℝ) + 1)
  apply add_lt_add_of_le_of_lt (x.property.1 hij.le)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

theorem positive_positiveStrictApprox {n : ℕ} (x : CChamber n) (k : ℕ) (i : Fin n) :
    0 < (positiveStrictApprox x k).val i := by
  change 0 < x.val i + (1 / ((k : ℝ) + 1)) * ((i : ℝ) + 1)
  apply add_pos_of_nonneg_of_pos (x.property.2 i)
  apply mul_pos (by positivity)
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
  linarith

theorem tendsto_positiveStrictApprox {n : ℕ} (x : CChamber n) :
    Filter.Tendsto (positiveStrictApprox x) Filter.atTop (nhds x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((i : ℝ) + 1)
  simpa [positiveStrictApprox] using tendsto_const_nhds.add hlim

/-- Positive collision-free points are dense even at zero and collision faces. -/
theorem dense_positive_collisionFree (n : ℕ) :
    Dense {x : CChamber n | CollisionFree x ∧ ∀ i, 0 < x.val i} := by
  intro x
  exact mem_closure_of_tendsto (tendsto_positiveStrictApprox x)
    (Filter.Eventually.of_forall fun k =>
      ⟨collisionFree_positiveStrictApprox x k, positive_positiveStrictApprox x k⟩)

theorem dense_collisionFree (n : ℕ) : Dense {x : CChamber n | CollisionFree x} :=
  (dense_positive_collisionFree n).mono fun _ hx => hx.1

/-- The global polynomial Poisson-link mass is nonnegative on the closed chamber. -/
theorem poissonLinkMass_nonneg {n : ℕ} (x : CChamber n) (y : DChamber n) :
    0 ≤ poissonLinkMass x y := by
  have hv : 0 ≤ vandermonde (dReal y) := (vandermonde_pos_of_strictMono (dReal_strictMono y)).le
  have hs : 0 ≤ schurAt x.val y := schurAt_nonneg y x.property.1 x.property.2
  unfold poissonLinkMass
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg hv hs) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
  · exact Finset.prod_nonneg fun j _ => Nat.cast_nonneg _

end LeanGateway
