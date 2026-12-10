module

public import LeanGateway.WishartRankOne
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Matrix
open scoped BigOperators NNReal ComplexOrder MatrixOrder

namespace LeanGateway.WishartRankOne

open WishartLaplaceUniqueness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- A square factor of the bordered completion. -/
def schurSquareFactor (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (c : ℝ≥0) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => Fin.cases (Fin.cases (Real.sqrt (c : ℝ) : ℂ) (fun _ => 0) i)
    (fun k => schurFactor L w i k) j

@[simp] theorem schurSquareFactor_mulVec_succ (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) (x : Fin (n + 1) → ℂ) (i : Fin n) :
    (schurSquareFactor L w c *ᵥ x) i.succ = (L *ᵥ (fun j => x j.succ)) i := by
  simp [schurSquareFactor, schurFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

@[simp] theorem schurSquareFactor_mulVec_zero (L : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) (c : ℝ≥0) (x : Fin (n + 1) → ℂ) :
    (schurSquareFactor L w c *ᵥ x) 0 =
      (Real.sqrt (c : ℝ) : ℂ) * x 0 + star w ⬝ᵥ (fun j => x j.succ) := by
  simp [schurSquareFactor, schurFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem schurSquareFactor_gram (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (c : ℝ≥0) :
    schurSquareFactor L w c * (schurSquareFactor L w c)ᴴ = (schurCompletion L w c).val := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [schurSquareFactor, schurCompletion, schurFactor, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, ← pow_two,
      ← Complex.ofReal_pow, add_comm]
  · simp [schurSquareFactor, schurCompletion, schurFactor, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero j)]
  · simp [schurSquareFactor, schurCompletion, schurFactor, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero i)]
  · simp [schurSquareFactor, schurCompletion, schurFactor, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]

theorem schurSquareFactor_isUnit {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsUnit L)
    (w : Fin n → ℂ) {c : ℝ≥0} (hc : 0 < c) : IsUnit (schurSquareFactor L w c) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have htail : (fun j : Fin n => x j.succ) = (fun j : Fin n => y j.succ) := by
    apply Matrix.mulVec_injective_of_isUnit hL
    funext i
    simpa only [schurSquareFactor_mulVec_succ] using congrFun hxy i.succ
  have hzero : x 0 = y 0 := by
    have hz := congrFun hxy 0
    simp only [schurSquareFactor_mulVec_zero, htail] at hz
    have hsqrt : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (c : ℝ) from hc)).ne'
    exact mul_left_cancel₀ hsqrt (add_right_cancel hz)
  funext i
  exact Fin.cases hzero (fun j => congrFun htail j) i

/-- Every strictly positive residual and invertible lower factor gives a positive-definite completion. -/
theorem schurCompletion_posDef {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsUnit L)
    (w : Fin n → ℂ) {c : ℝ≥0} (hc : 0 < c) : (schurCompletion L w c).val.PosDef := by
  rw [← schurSquareFactor_gram]
  exact Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_iff_isUnit.mpr (schurSquareFactor_isUnit hL w hc))

private theorem schurCompletion_decompose (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : X.IsHermitian) (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (hbottom : L * Lᴴ = X.submatrix Fin.succ Fin.succ)
    (hcross : L *ᵥ w = fun i => X i.succ 0) :
    X = (schurCompletion L w 0).val + Matrix.single 0 0 (X 0 0 - star w ⬝ᵥ w) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Matrix.add_apply, schurCompletion_corner, NNReal.coe_zero,
      Complex.ofReal_zero, zero_add, Matrix.single_apply, and_self, ite_true]
    ring
  · simp only [Matrix.add_apply, Matrix.single_apply, Ne.symm (Fin.succ_ne_zero j), and_false, ite_false, add_zero]
    rw [← hX.apply 0 j.succ, ← (schurCompletion L w 0).property.isHermitian.apply 0 j.succ,
      schurCompletion_crossBlock, congrFun hcross j]
  · simp only [Matrix.add_apply, Matrix.single_apply, Ne.symm (Fin.succ_ne_zero i), false_and, ite_false, add_zero,
      schurCompletion_crossBlock]
    exact (congrFun hcross i).symm
  · simp only [Matrix.add_apply, Matrix.single_apply, Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j), false_and, ite_false, add_zero,
      schurCompletion_bottomBlock]
    exact (congrFun (congrFun hbottom i) j).symm

private theorem schurResidual_pos (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : X.PosDef) {L : Matrix (Fin n) (Fin n) ℂ} (hL : IsUnit L) (w : Fin n → ℂ)
    (hbottom : L * Lᴴ = X.submatrix Fin.succ Fin.succ)
    (hcross : L *ᵥ w = fun i => X i.succ 0) : 0 < X 0 0 - star w ⬝ᵥ w := by
  let v : Fin (n + 1) → ℂ := Fin.cons 1 (-((Lᴴ)⁻¹ *ᵥ w))
  have hLH : IsUnit Lᴴ := (Matrix.isUnit_conjTranspose L).mpr hL
  have hLt : Lᴴ *ᵥ ((Lᴴ)⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLH), Matrix.one_mulVec]
  have hAv : (schurFactor L w)ᴴ *ᵥ v = 0 := by
    ext j
    change (∑ i : Fin (n + 1), star (schurFactor L w i j) * v i) = 0
    rw [Fin.sum_univ_succ]
    simp only [schurFactor, Fin.cases_zero, Fin.cases_succ, v, Fin.cons_zero, Fin.cons_succ,
      star_star, mul_one]
    change w j + (Lᴴ *ᵥ (-((Lᴴ)⁻¹ *ᵥ w))) j = 0
    rw [Matrix.mulVec_neg, hLt]
    simp
  have hR : (schurCompletion L w 0).val *ᵥ v = 0 := by
    change (schurFactor L w * (schurFactor L w)ᴴ + (0 : ℝ) • Matrix.single 0 0 1) *ᵥ v = 0
    simp only [zero_smul, add_zero, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  have hq : star v ⬝ᵥ (X *ᵥ v) = X 0 0 - star w ⬝ᵥ w := by
    rw [schurCompletion_decompose X hX.isHermitian L w hbottom hcross,
      Matrix.add_mulVec, dotProduct_add, hR, dotProduct_zero, zero_add, Matrix.single_mulVec_eq]
    simp [v]
  rw [← hq]
  apply hX.dotProduct_mulVec_pos
  intro hv
  have hv0 := congrFun hv 0
  simp [v] at hv0

/-- Every positive-definite matrix has the bordered Schur parameterization with
an invertible lower factor and a strictly positive scalar residual. -/
theorem exists_schurCompletion_of_posDef (X : PSDCone (n + 1)) (hX : X.val.PosDef) :
    ∃ (L : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (c : ℝ≥0),
      IsUnit L ∧ 0 < c ∧ X = schurCompletion L w c := by
  let B := X.val.submatrix Fin.succ Fin.succ
  have hB : B.PosDef := hX.submatrix (Fin.succ_injective n)
  let L := CFC.sqrt B
  have hLH : Lᴴ = L := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hLL : L * Lᴴ = B := by
    rw [hLH, ← pow_two]
    exact CFC.sq_sqrt B hB.posSemidef.nonneg
  have hL : IsUnit L := by
    apply (Matrix.isUnit_iff_isUnit_det L).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hBdet : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit).ne_zero
    apply hBdet
    rw [← hLL, Matrix.det_mul, hzero, zero_mul]
  let b : Fin n → ℂ := fun i => X.val i.succ 0
  let w := L⁻¹ *ᵥ b
  have hcross : L *ᵥ w = b := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hL), Matrix.one_mulVec]
  have hr := schurResidual_pos X.val hX hL w hLL hcross
  let c : ℝ≥0 := ⟨(X.val 0 0 - star w ⬝ᵥ w).re, (Complex.pos_iff.mp hr).1.le⟩
  have hc : 0 < c := (Complex.pos_iff.mp hr).1
  have hcEq : (c : ℂ) = X.val 0 0 - star w ⬝ᵥ w := by
    apply Complex.ext
    · rfl
    · exact (Complex.pos_iff.mp hr).2
  refine ⟨L, w, c, hL, hc, ?_⟩
  apply Subtype.ext
  rw [schurCompletion_decompose X.val hX.isHermitian L w hLL hcross]
  change (schurFactor L w * (schurFactor L w)ᴴ + (0 : ℝ) • Matrix.single 0 0 1) +
      Matrix.single 0 0 (X.val 0 0 - star w ⬝ᵥ w) =
    schurFactor L w * (schurFactor L w)ᴴ + (c : ℝ) • Matrix.single 0 0 1
  simp only [zero_smul, add_zero]
  congr 1
  rw [← hcEq]
  ext i j
  simp [Matrix.single_apply]


end
end LeanGateway.WishartRankOne
