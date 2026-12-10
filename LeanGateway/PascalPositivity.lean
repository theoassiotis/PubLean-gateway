module

public import LeanGateway.AlternantPositivity
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import DetStructures.KarlinMcGregor.CauchyBinet

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace LeanGateway

open scoped BigOperators NNReal
open Matrix Finset

/-- Ordered Cauchy–Binet preserves total nonnegativity of finite matrices. -/
theorem totallyNonneg_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) : (A * B).IsTotallyNonneg := by
  classical
  intro n rows cols hrows hcols
  change 0 ≤ (Matrix.of fun i j => ∑ k, A (rows i) k * B k (cols j)).det
  rw [DetStructures.KM.FiniteCauchyBinet.determinant_comp]
  exact Finset.sum_nonneg fun g _ => mul_nonneg (hA hrows g.property) (hB g.property hcols)

/-- Nonnegative lower bidiagonal matrices are totally nonnegative. -/
theorem totallyNonneg_of_lower_bidiagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hband : ∀ i j, A i j ≠ 0 → (i : ℕ) = j ∨ (i : ℕ) = j + 1) :
    A.IsTotallyNonneg := by
  classical
  intro n rows cols hrows hcols
  rw [Matrix.det_apply']
  have hz (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
      (∏ i, A (rows (σ i)) (cols i)) = 0 := by
    by_contra hprod
    have hentry (i : Fin n) : A (rows (σ i)) (cols i) ≠ 0 := by
      intro hzero
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    have hm : StrictMono σ := by
      intro i j hij
      by_contra hle
      have hne : (σ i).val ≠ (σ j).val := by
        intro he
        exact hij.ne (σ.injective (Fin.ext he))
      have hji : σ j < σ i := by omega
      have hr := hrows hji
      have hc := hcols hij
      have hi := hband _ _ (hentry i)
      have hj := hband _ _ (hentry j)
      change (rows (σ j)).val < (rows (σ i)).val at hr
      change (cols i).val < (cols j).val at hc
      omega
    exact hσ (Equiv.ext fun i => congrFun hm.eq_id i)
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      Matrix.submatrix_apply, Equiv.Perm.one_apply]
    exact Finset.prod_nonneg fun i _ => hA _ _
  · intro σ _ hσ
    rw [show (∏ i, (A.submatrix rows cols) (σ i) i) = 0 from hz σ hσ, mul_zero]
  · simp

/-- Positive row and column weights preserve total nonnegativity. -/
theorem totallyNonneg_diagonal_scale {ι : Type*} [PartialOrder ι]
    {A : Matrix ι ι ℝ} (hA : A.IsTotallyNonneg) {r c : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    (Matrix.of fun i j => r i * (c j * A i j)).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  change 0 ≤ (Matrix.of fun i j => r (rows i) * (c (cols j) * A (rows i) (cols j))).det
  have hrow := Matrix.det_mul_row (fun j => c (cols j)) (A.submatrix rows cols)
  change (Matrix.of fun i j => c (cols j) * A (rows i) (cols j)).det =
    (∏ i, c (cols i)) * (A.submatrix rows cols).det at hrow
  rw [Matrix.det_mul_column]
  change 0 ≤ (∏ i, r (rows i)) * (Matrix.of fun i j => c (cols j) * A (rows i) (cols j)).det
  rw [hrow]
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hr _) (mul_nonneg
    (Finset.prod_nonneg fun j _ => hc _) (hA hrows hcols))

/-- A single parallel adjacent-row addition in the Pascal factorization. -/
noncomputable def pascalStep (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + Matrix.of fun i j => if i.val = j.val + 1 ∧ k ≤ i.val then 1 else 0

private theorem pascalStep_totallyNonneg (m k : ℕ) : (pascalStep m k).IsTotallyNonneg := by
  apply totallyNonneg_of_lower_bidiagonal
  · intro i j
    simp only [pascalStep, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro i j hij
    simp only [pascalStep, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply] at hij
    by_cases h : i = j
    · exact Or.inl (congrArg Fin.val h)
    · right
      by_contra h'
      simp [h, h'] at hij

/-- The Pascal factorization after `k` parallel row-addition stages. -/
noncomputable def pascalStage (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j ≤ i then ((min i.val k).choose (i.val - j.val) : ℝ) else 0

private theorem pascalStep_mul_apply {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (hi : 0 < i.val) :
    (pascalStep m k * A) i j = A i j +
      if k ≤ i.val then A ⟨i.val - 1, by omega⟩ j else 0 := by
  classical
  rw [pascalStep, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin m)]
  · simp only [Matrix.of_apply]
    change (if i.val = i.val - 1 + 1 ∧ k ≤ i.val then (1 : ℝ) else 0) * _ = _
    simp only [show (i.val = i.val - 1 + 1 ∧ k ≤ i.val) ↔ k ≤ i.val by omega]
    split_ifs <;> simp
  · intro a _ ha
    have hne : ¬i.val = a.val + 1 := by
      intro he
      apply ha
      apply Fin.ext
      change a.val = i.val - 1
      omega
    simp [hne]
  · simp

private theorem pascalStep_mul_zero {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) (hi : i.val = 0) : (pascalStep m k * A) i j = A i j := by
  rw [pascalStep, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  have hz : (Matrix.of (fun a b : Fin m =>
      if a.val = b.val + 1 ∧ k ≤ a.val then (1 : ℝ) else 0) * A) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    have hne : ¬i.val = a.val + 1 := by omega
    simp [hne]
  rw [hz, add_zero]

@[simp] theorem pascalStage_zero (m : ℕ) : pascalStage m 0 = 1 := by
  ext i j
  simp only [pascalStage, Matrix.of_apply, Nat.min_zero, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · by_cases hji : j ≤ i
    · have hl : 0 < i.val - j.val := by
        have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
        change j.val ≤ i.val at hji
        omega
      simp [h, hji, Nat.choose_eq_zero_of_lt hl]
    · simp [h, hji]

/-- Pascal's addition law is exactly multiplication by a nonnegative bidiagonal step. -/
theorem pascalStage_succ (m k : ℕ) :
    pascalStage m (k + 1) = pascalStep m (k + 1) * pascalStage m k := by
  ext i j
  by_cases hi : i.val = 0
  · rw [pascalStep_mul_zero _ _ _ hi]
    simp [pascalStage, hi]
  have hip : 0 < i.val := Nat.pos_of_ne_zero hi
  rw [pascalStep_mul_apply _ _ _ hip]
  by_cases hik : i.val ≤ k
  · have hk : ¬k + 1 ≤ i.val := by omega
    simp [pascalStage, hk, Nat.min_eq_left hik, Nat.min_eq_left (by omega : i.val ≤ k + 1)]
  have hki : k + 1 ≤ i.val := by omega
  let pred : Fin m := ⟨i.val - 1, by omega⟩
  have hpred : k ≤ pred.val := by dsimp [pred]; omega
  have hm0 : min i.val k = k := Nat.min_eq_right (by omega)
  have hm1 : min i.val (k + 1) = k + 1 := Nat.min_eq_right hki
  have hmp : min pred.val k = k := Nat.min_eq_right hpred
  change (if j ≤ i then ((min i.val (k + 1)).choose (i.val - j.val) : ℝ) else 0) =
    (if j ≤ i then ((min i.val k).choose (i.val - j.val) : ℝ) else 0) +
      if k + 1 ≤ i.val then pascalStage m k pred j else 0
  rw [ite_eq_left hki]
  by_cases hji : j < i
  · have hjp : j ≤ pred := by change j.val ≤ pred.val; dsimp [pred]; exact Nat.le_sub_one_of_lt hji
    have he : i.val - j.val = pred.val - j.val + 1 := by dsimp [pred]; omega
    simp only [hji.le, ite_eq_left, pascalStage, Matrix.of_apply, hjp, hm0, hm1, hmp]
    rw [he, Nat.choose_succ_succ, Nat.cast_add]
    ring
  · by_cases hji' : j = i
    · subst j
      have hn : ¬i ≤ pred := by change ¬i.val ≤ pred.val; dsimp [pred]; omega
      simp [pascalStage, pred, hn, hm0, hm1]
    · have hj : ¬j ≤ i := by omega
      have hjp : ¬j ≤ pred := by change ¬j.val ≤ pred.val; dsimp [pred]; omega
      simp [pascalStage, hj, hjp]

/-- Every finite principal Pascal matrix is totally nonnegative. -/
theorem pascalStage_totallyNonneg (m k : ℕ) : (pascalStage m k).IsTotallyNonneg := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pascalStage_succ]
    exact totallyNonneg_mul (pascalStep_totallyNonneg _ _) ih

/-- Total nonnegativity of the finite Pascal matrix. -/
theorem finite_pascal_totallyNonneg (m : ℕ) :
    (Matrix.of fun i j : Fin m => (i.val.choose j.val : ℝ)).IsTotallyNonneg := by
  have he : (Matrix.of fun i j : Fin m => (i.val.choose j.val : ℝ)) = pascalStage m m := by
    ext i j
    simp only [pascalStage, Matrix.of_apply, Nat.min_eq_left i.isLt.le]
    by_cases hji : j ≤ i
    · rw [ite_eq_left hji, Nat.choose_symm hji]
    · rw [ite_eq_right hji, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [he]
  exact pascalStage_totallyNonneg _ _

/-- Every finite ordered minor of the infinite Pascal matrix is nonnegative. -/
theorem pascal_totallyNonneg :
    (Matrix.of fun i j : ℕ => (i.choose j : ℝ)).IsTotallyNonneg := by
  classical
  intro n rows cols hrows hcols
  let m := (∑ i, rows i) + (∑ i, cols i) + 1
  have hr (i : Fin n) : rows i < m := by
    have hs := Finset.single_le_sum (s := Finset.univ) (f := rows)
      (fun j _ => Nat.zero_le (rows j)) (Finset.mem_univ i)
    dsimp [m]
    omega
  have hc (i : Fin n) : cols i < m := by
    have hs := Finset.single_le_sum (s := Finset.univ) (f := cols)
      (fun j _ => Nat.zero_le (cols j)) (Finset.mem_univ i)
    dsimp [m]
    omega
  let r : Fin n → Fin m := fun i => ⟨rows i, hr i⟩
  let c : Fin n → Fin m := fun i => ⟨cols i, hc i⟩
  have hrmono : StrictMono r := hrows
  have hcmono : StrictMono c := hcols
  exact finite_pascal_totallyNonneg m hrmono hcmono

/-- Binomial thinning is a positive diagonal scaling of Pascal. -/
theorem binomialMass_totallyNonneg_of_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (Matrix.of fun a k : ℕ => binomialMass p a k).IsTotallyNonneg := by
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have hscale := totallyNonneg_diagonal_scale pascal_totallyNonneg
    (r := fun a => (1 - p) ^ a) (c := fun k => p ^ k / (1 - p) ^ k)
    (fun a => (pow_pos hq a).le) (fun k => (div_pos (pow_pos hp k) (pow_pos hq k)).le)
  have he : (Matrix.of fun a k : ℕ => binomialMass p a k) =
      Matrix.of (fun a k : ℕ => (1 - p) ^ a * (p ^ k / (1 - p) ^ k * (a.choose k : ℝ))) := by
    ext a k
    simp only [Matrix.of_apply, binomialMass]
    by_cases hka : k ≤ a
    · rw [ite_eq_left hka]
      have hpow : (1 - p) ^ a = (1 - p) ^ k * (1 - p) ^ (a - k) := by
        rw [← pow_add, Nat.add_sub_of_le hka]
      rw [hpow]
      field_simp
    · rw [ite_eq_right hka, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hka)]
      simp
  rw [he]
  exact hscale

/-- Total nonnegativity extends to the endpoint thinning probabilities. -/
theorem binomialMass_totallyNonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (Matrix.of fun a k : ℕ => binomialMass p a k).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  have hf : Continuous (fun q : ℝ => (Matrix.of fun i j : Fin n =>
      binomialMass q (rows i) (cols j)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun q : ℝ => binomialMass q (rows i) (cols j))
    unfold binomialMass
    split_ifs <;> fun_prop
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ {q | 0 ≤ (Matrix.of fun i j : Fin n =>
      binomialMass q (rows i) (cols j)).det} := by
    intro q hq
    exact binomialMass_totallyNonneg_of_pos hq.1 hq.2 hrows hcols
  have hcl := closure_minimal hs (isClosed_le continuous_const hf)
  apply hcl
  rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
  exact ⟨hp, hp'⟩

/-- The shifted negative-binomial birth matrix is a diagonal scaling of
transposed Pascal when the scale is positive. -/
theorem shiftedNegativeBinomial_totallyNonneg_of_pos {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) :
    (Matrix.of fun k b : ℕ => if k ≤ b then negativeBinomialMass (β + (k : ℝ)) d (b - k)
      else 0).IsTotallyNonneg := by
  let r : ℕ → ℝ := fun k => (k.factorial : ℝ) / (Real.Gamma (β + (k : ℝ)) * d ^ k)
  let c : ℕ → ℝ := fun b => Real.Gamma (β + (b : ℝ)) * d ^ b /
    ((b.factorial : ℝ) * (1 + d) ^ (β + (b : ℝ)))
  have hr (k : ℕ) : 0 ≤ r k := by
    dsimp [r]
    have hg := Real.Gamma_pos_of_pos (show 0 < β + (k : ℝ) by positivity)
    positivity
  have hc (b : ℕ) : 0 ≤ c b := by
    dsimp [c]
    have hg := Real.Gamma_pos_of_pos (show 0 < β + (b : ℝ) by positivity)
    positivity
  have hs := totallyNonneg_diagonal_scale pascal_totallyNonneg.transpose hr hc
  have he : (Matrix.of fun k b : ℕ =>
      if k ≤ b then negativeBinomialMass (β + (k : ℝ)) d (b - k) else 0) =
      Matrix.of (fun k b : ℕ => r k * (c b * (b.choose k : ℝ))) := by
    ext k b
    simp only [Matrix.of_apply]
    by_cases hkb : k ≤ b
    · rw [ite_eq_left hkb]
      have hshape : β + (k : ℝ) + ((b - k : ℕ) : ℝ) = β + (b : ℝ) := by
        rw [Nat.cast_sub hkb]
        ring
      have hpow : d ^ b = d ^ k * d ^ (b - k) := by rw [← pow_add, Nat.add_sub_of_le hkb]
      unfold negativeBinomialMass
      rw [hshape, Nat.cast_choose ℝ hkb]
      dsimp [r, c]
      rw [hpow]
      have hg : Real.Gamma (β + (k : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < β + (k : ℝ))).ne'
      have hd0 := hd.ne'
      have hbase : (1 + d) ^ (β + (b : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
      have hb0 : (b.factorial : ℝ) ≠ 0 := by positivity
      have hbk0 : ((b-k).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [ite_eq_right hkb, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkb)]
      simp
  rw [he]
  exact hs

/-- The zero birth scale is the identity matrix, and positive scales are Pascal scalings. -/
theorem shiftedNegativeBinomial_totallyNonneg {β d : ℝ}
    (hβ : 0 < β) (hd : 0 ≤ d) :
    (Matrix.of fun k b : ℕ => if k ≤ b then negativeBinomialMass (β + (k : ℝ)) d (b - k)
      else 0).IsTotallyNonneg := by
  rcases hd.eq_or_lt with rfl | hd
  · have he : (Matrix.of fun k b : ℕ =>
        if k ≤ b then negativeBinomialMass (β + (k : ℝ)) 0 (b - k) else 0) = 1 := by
      ext k b
      simp only [Matrix.of_apply, Matrix.one_apply]
      by_cases hkb : k ≤ b
      · rw [ite_eq_left hkb]
        by_cases he : k = b
        · subst b
          have hg : Real.Gamma (β + (k : ℝ)) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by positivity : 0 < β + (k : ℝ))).ne'
          simp [negativeBinomialMass, hg]
        · have hm : b - k ≠ 0 := by omega
          simp [negativeBinomialMass, zero_pow hm, he]
      · have he : k ≠ b := by omega
        simp [hkb, he]
    rw [he]
    exact Matrix.IsTotallyNonneg.one
  · exact shiftedNegativeBinomial_totallyNonneg_of_pos hβ hd

/-- Total nonnegativity of the exact thinning and shifted-birth convolution. -/
theorem affineDiscreteMass_totallyNonneg {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : (u : ℝ) ≤ 1 + (d : ℝ)) :
    (Matrix.of fun a b : ℕ => affineDiscreteMass β u d a b).IsTotallyNonneg := by
  classical
  let p : ℝ := (u : ℝ) / (1 + (d : ℝ))
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr hu
  have hbin := binomialMass_totallyNonneg hp0 hp1
  have hnb := shiftedNegativeBinomial_totallyNonneg hβ d.coe_nonneg
  intro n rows cols hrows hcols
  let m : ℕ := (∑ i, rows i) + 1
  have hm (i : Fin n) : rows i + 1 ≤ m := by
    have hs := Finset.single_le_sum (s := Finset.univ) (f := rows)
      (fun j _ => Nat.zero_le (rows j)) (Finset.mem_univ i)
    dsimp [m]
    omega
  let A : Matrix (Fin n) (Fin m) ℝ := fun i k => binomialMass p (rows i) k.val
  let B : Matrix (Fin m) (Fin n) ℝ := fun k j =>
    if k.val ≤ cols j then negativeBinomialMass (β + (k.val : ℝ)) d (cols j - k.val) else 0
  have hentry (i j : Fin n) :
      (∑ k : Fin m, A i k * B k j) = affineDiscreteMass β u d (rows i) (cols j) := by
    rw [affineDiscreteMass]
    change (∑ k : Fin m, binomialMass p (rows i) k.val *
      (if k.val ≤ cols j then negativeBinomialMass (β + (k.val : ℝ)) d (cols j - k.val) else 0)) = _
    simp only [mul_ite, mul_zero]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ cols j then
      binomialMass p (rows i) k * negativeBinomialMass (β + (k : ℝ)) d (cols j - k) else 0) m]
    symm
    have hsmall : (∑ k ∈ Finset.range (min (rows i) (cols j) + 1),
        binomialMass p (rows i) k * negativeBinomialMass (β + (k : ℝ)) d (cols j - k)) =
        ∑ k ∈ Finset.range (min (rows i) (cols j) + 1),
          if k ≤ cols j then binomialMass p (rows i) k *
            negativeBinomialMass (β + (k : ℝ)) d (cols j - k) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left (by have := Finset.mem_range.mp hk; omega)]
    rw [hsmall]
    apply Finset.sum_subset (Finset.range_mono (by have := hm i; omega))
    intro k hk hnot
    by_cases hkb : k ≤ cols j
    · have hka : ¬k ≤ rows i := by
        have hn : ¬k < min (rows i) (cols j) + 1 := by simpa using hnot
        omega
      simp [hkb, binomialMass, hka]
    · simp [hkb]
  have he : (Matrix.of fun i j : Fin n => affineDiscreteMass β u d (rows i) (cols j)) =
      Matrix.of (fun i j => ∑ k, A i k * B k j) := by
    ext i j
    exact (hentry i j).symm
  change 0 ≤ (Matrix.of fun i j : Fin n => affineDiscreteMass β u d (rows i) (cols j)).det
  rw [he, DetStructures.KM.FiniteCauchyBinet.determinant_comp]
  apply Finset.sum_nonneg
  intro g _
  have hg : StrictMono (fun i => (g.val i).val) := Fin.val_strictMono.comp g.property
  exact mul_nonneg (hbin hrows hg) (hnb hg hcols)

/-- The ordered affine density is nonnegative throughout its admissible parameter range. -/
theorem discreteAffineDensity_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : (u : ℝ) ≤ 1 + (d : ℝ)) (x y : DChamber n) :
    0 ≤ discreteAffineDensity β u d x y := by
  have hx : 0 < vandermonde (dReal x) := vandermonde_pos_of_strictMono (dReal_strictMono x)
  have hy : 0 < vandermonde (dReal y) := vandermonde_pos_of_strictMono (dReal_strictMono y)
  have hdet := affineDiscreteMass_totallyNonneg hβ u d hu x.property y.property
  unfold discreteAffineDensity
  exact mul_nonneg (div_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg u.coe_nonneg _)) hy.le) hx.le) hdet

/-- Positive diagonal row and column weights preserve strict determinant positivity. -/
theorem det_diagonal_scale_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : 0 < A.det) {r c : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i) :
    0 < (Matrix.of fun i j => r i * (c j * A i j)).det := by
  have he : (Matrix.of fun i j => r i * (c j * A i j)) =
      Matrix.diagonal r * A * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun i _ => hr i) hA) (Finset.prod_pos fun j _ => hc j)

/-- Packed columns of Pascal have positive determinant at every increasing set of rows. -/
theorem det_pascal_packed_pos {n : ℕ} (x : DChamber n) :
    0 < (Matrix.of fun i j : Fin n => (x.val i |>.choose j.val : ℝ)).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (descPochhammer ℝ j.val).eval (x.val i : ℝ)
  have hA : 0 < A.det := by
    change 0 < (Matrix.of fun i j : Fin n => (descPochhammer ℝ j.val).eval (dReal x i)).det
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (dReal x)
      (fun j : Fin n => descPochhammer ℝ j.val)
      (fun j => descPochhammer_natDegree ℝ j.val) (fun j => monic_descPochhammer ℝ j.val)]
    exact vandermonde_pos_of_strictMono (dReal_strictMono x)
  have he : (Matrix.of fun i j : Fin n => (x.val i |>.choose j.val : ℝ)) =
      Matrix.of (fun i j => (j.val.factorial : ℝ)⁻¹ * A i j) := by
    ext i j
    rw [Matrix.of_apply, Nat.cast_choose_eq_descPochhammer_div ℝ]
    simp only [A, Matrix.of_apply, div_eq_mul_inv, mul_comm]
  rw [he, Matrix.det_mul_row]
  exact mul_pos (Finset.prod_pos fun j _ => inv_pos.mpr (by positivity)) hA

/-- Strict positivity of the packed-column thinning minor. -/
theorem det_binomialMass_packed_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (x : DChamber n) :
    0 < (Matrix.of fun i j : Fin n => binomialMass p (x.val i) j.val).det := by
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  let r : Fin n → ℝ := fun i => (1 - p) ^ x.val i
  let c : Fin n → ℝ := fun j => p ^ j.val / (1 - p) ^ j.val
  have he : (Matrix.of fun i j : Fin n => binomialMass p (x.val i) j.val) =
      Matrix.of (fun i j => r i * (c j * (x.val i |>.choose j.val : ℝ))) := by
    ext i j
    simp only [Matrix.of_apply, binomialMass]
    dsimp [r, c]
    by_cases hji : j.val ≤ x.val i
    · rw [ite_eq_left hji]
      have hpow : (1 - p) ^ x.val i = (1 - p) ^ j.val * (1 - p) ^ (x.val i - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le hji]
      rw [hpow]
      field_simp
    · rw [ite_eq_right hji, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hji)]
      simp
  rw [he]
  exact det_diagonal_scale_pos (det_pascal_packed_pos x)
    (fun i => pow_pos hq _) (fun j => div_pos (pow_pos hp _) (pow_pos hq _))

/-- Strict positivity of the packed-row shifted negative-binomial minor. -/
theorem det_shiftedNegativeBinomial_packed_pos {n : ℕ} {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (y : DChamber n) :
    0 < (Matrix.of fun i j : Fin n => if i.val ≤ y.val j then
      negativeBinomialMass (β + (i.val : ℝ)) d (y.val j - i.val) else 0).det := by
  let r : Fin n → ℝ := fun i => (i.val.factorial : ℝ) / (Real.Gamma (β + (i.val : ℝ)) * d ^ i.val)
  let c : Fin n → ℝ := fun j => Real.Gamma (β + (y.val j : ℝ)) * d ^ y.val j /
    ((y.val j |>.factorial : ℝ) * (1 + d) ^ (β + (y.val j : ℝ)))
  have hr (i : Fin n) : 0 < r i := by
    dsimp [r]
    have hg := Real.Gamma_pos_of_pos (show 0 < β + (i.val : ℝ) by positivity)
    positivity
  have hc (j : Fin n) : 0 < c j := by
    dsimp [c]
    have hg := Real.Gamma_pos_of_pos (show 0 < β + (y.val j : ℝ) by positivity)
    positivity
  have hA : 0 < (Matrix.of fun i j : Fin n => (y.val j |>.choose i.val : ℝ)).det := by
    rw [show (Matrix.of fun i j : Fin n => (y.val j |>.choose i.val : ℝ)) =
      (Matrix.of fun i j : Fin n => (y.val i |>.choose j.val : ℝ)).transpose from rfl,
      Matrix.det_transpose]
    exact det_pascal_packed_pos y
  have he : (Matrix.of fun i j : Fin n => if i.val ≤ y.val j then
      negativeBinomialMass (β + (i.val : ℝ)) d (y.val j - i.val) else 0) =
      Matrix.of (fun i j => r i * (c j * (y.val j |>.choose i.val : ℝ))) := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases hkb : i.val ≤ y.val j
    · rw [ite_eq_left hkb]
      have hshape : β + (i.val : ℝ) + ((y.val j - i.val : ℕ) : ℝ) = β + (y.val j : ℝ) := by
        rw [Nat.cast_sub hkb]
        ring
      have hpow : d ^ y.val j = d ^ i.val * d ^ (y.val j - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le hkb]
      unfold negativeBinomialMass
      rw [hshape, Nat.cast_choose ℝ hkb]
      dsimp [r, c]
      rw [hpow]
      have hg : Real.Gamma (β + (i.val : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < β + (i.val : ℝ))).ne'
      have hd0 := hd.ne'
      have hbase : (1 + d) ^ (β + (y.val j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hk0 : (i.val.factorial : ℝ) ≠ 0 := by positivity
      have hb0 : (y.val j |>.factorial : ℝ) ≠ 0 := by positivity
      have hbk0 : ((y.val j - i.val).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · rw [ite_eq_right hkb, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkb)]
      simp
  rw [he]
  exact det_diagonal_scale_pos hA hr hc

/-- In the interior parameter range every ordered affine minor is strictly positive. -/
theorem det_affineDiscreteMass_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : 0 < u) (hd : 0 < d) (hu' : (u : ℝ) < 1 + (d : ℝ)) (x y : DChamber n) :
    0 < (Matrix.of fun i j : Fin n => affineDiscreteMass β u d (x.val i) (y.val j)).det := by
  classical
  let p : ℝ := (u : ℝ) / (1 + (d : ℝ))
  have hp0 : 0 < p := div_pos (show 0 < (u : ℝ) from hu) (by positivity)
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr hu'
  have hbin := binomialMass_totallyNonneg hp0.le hp1.le
  have hnb := shiftedNegativeBinomial_totallyNonneg hβ d.coe_nonneg
  let m : ℕ := (∑ i, x.val i) + n + 1
  have hm (i : Fin n) : x.val i + 1 ≤ m := by
    have hs := Finset.single_le_sum (s := Finset.univ) (f := x.val)
      (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ i)
    dsimp [m]
    omega
  let A : Matrix (Fin n) (Fin m) ℝ := fun i k => binomialMass p (x.val i) k.val
  let B : Matrix (Fin m) (Fin n) ℝ := fun k j =>
    if k.val ≤ y.val j then negativeBinomialMass (β + (k.val : ℝ)) d (y.val j - k.val) else 0
  have hentry (i j : Fin n) :
      (∑ k : Fin m, A i k * B k j) = affineDiscreteMass β u d (x.val i) (y.val j) := by
    rw [affineDiscreteMass]
    change (∑ k : Fin m, binomialMass p (x.val i) k.val *
      (if k.val ≤ y.val j then negativeBinomialMass (β + (k.val : ℝ)) d (y.val j - k.val) else 0)) = _
    simp only [mul_ite, mul_zero]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ y.val j then
      binomialMass p (x.val i) k * negativeBinomialMass (β + (k : ℝ)) d (y.val j - k) else 0) m]
    symm
    have hsmall : (∑ k ∈ Finset.range (min (x.val i) (y.val j) + 1),
        binomialMass p (x.val i) k * negativeBinomialMass (β + (k : ℝ)) d (y.val j - k)) =
        ∑ k ∈ Finset.range (min (x.val i) (y.val j) + 1),
          if k ≤ y.val j then binomialMass p (x.val i) k *
            negativeBinomialMass (β + (k : ℝ)) d (y.val j - k) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left (by have := Finset.mem_range.mp hk; omega)]
    rw [hsmall]
    apply Finset.sum_subset (Finset.range_mono (by have := hm i; omega))
    intro k hk hnot
    by_cases hkb : k ≤ y.val j
    · have hka : ¬k ≤ x.val i := by
        have hn : ¬k < min (x.val i) (y.val j) + 1 := by simpa using hnot
        omega
      simp [hkb, binomialMass, hka]
    · simp [hkb]
  have he : (Matrix.of fun i j : Fin n => affineDiscreteMass β u d (x.val i) (y.val j)) =
      Matrix.of (fun i j => ∑ k, A i k * B k j) := by
    ext i j
    exact (hentry i j).symm
  rw [he, DetStructures.KM.FiniteCauchyBinet.determinant_comp]
  have hnonneg (g : DetStructures.KM.FiniteCauchyBinet.Increasing n m) :
      0 ≤ (Matrix.of fun i j => A i (g.val j)).det *
        (Matrix.of fun i j => B (g.val i) j).det := by
    have hg : StrictMono (fun i => (g.val i).val) := Fin.val_strictMono.comp g.property
    exact mul_nonneg (hbin x.property hg) (hnb hg y.property)
  let packed : DetStructures.KM.FiniteCauchyBinet.Increasing n m :=
    ⟨fun i => ⟨i.val, by have hi := i.isLt; dsimp [m]; omega⟩, fun i j hij => hij⟩
  have hpacked : 0 < (Matrix.of fun i j => A i (packed.val j)).det *
      (Matrix.of fun i j => B (packed.val i) j).det :=
    mul_pos (det_binomialMass_packed_pos hp0 hp1 x)
      (det_shiftedNegativeBinomial_packed_pos hβ (show 0 < (d : ℝ) from hd) y)
  exact lt_of_lt_of_le hpacked (Finset.single_le_sum (fun g _ => hnonneg g) (Finset.mem_univ packed))

/-- The continuous-time ordered discrete transition density is everywhere positive
when both elementary factors are in their interior parameter ranges. -/
theorem discreteAffineDensity_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) (u d : ℝ≥0)
    (hu : 0 < u) (hd : 0 < d) (hu' : (u : ℝ) < 1 + (d : ℝ)) (x y : DChamber n) :
    0 < discreteAffineDensity β u d x y := by
  have hx : 0 < vandermonde (dReal x) := vandermonde_pos_of_strictMono (dReal_strictMono x)
  have hy : 0 < vandermonde (dReal y) := vandermonde_pos_of_strictMono (dReal_strictMono y)
  unfold discreteAffineDensity
  exact mul_pos (div_pos (mul_pos (inv_pos.mpr (pow_pos (show 0 < (u : ℝ) from hu) _)) hy) hx)
    (det_affineDiscreteMass_pos hβ u d hu hd hu' x y)

end LeanGateway
