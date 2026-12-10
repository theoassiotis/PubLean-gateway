module

public import LeanGateway.Statements
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace LeanGateway

open scoped BigOperators
open Finset

noncomputable section

/-- Complete homogeneous polynomials are the coefficients of the product of geometric series. -/
theorem completeHomogeneous_eq_coeff {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    completeHomogeneous x k =
      PowerSeries.coeff k (∏ i, PowerSeries.mk fun a : ℕ => x i ^ a) := by
  classical
  rw [PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  unfold completeHomogeneous
  rw [← Finset.sum_filter]
  apply Finset.sum_bij
    (fun a _ => Finsupp.equivFunOnFinite.symm (fun i => (a i).val))
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    apply Finset.mem_finsuppAntidiag.mpr
    exact ⟨ha, Finset.subset_univ _⟩
  · intro a ha b hb hab
    funext i
    apply Fin.ext
    exact DFunLike.congr_fun hab i
  · intro a ha
    have hsum : ∑ i, a i = k := (Finset.mem_finsuppAntidiag.mp ha).1
    have hbound (i : Fin n) : a i < k + 1 := by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
      omega
    refine ⟨fun i => ⟨a i, hbound i⟩, ?_, ?_⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hsum
    · exact Finsupp.ext fun _ => rfl
  · intro a ha
    rfl

@[simp] theorem completeHomogeneous_zero {n : ℕ} (x : Fin n → ℝ) :
    completeHomogeneous x 0 = 1 := by
  classical
  simp [completeHomogeneous]

theorem completeHomogeneous_nonneg {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (k : ℕ) : 0 ≤ completeHomogeneous x k := by
  classical
  apply Finset.sum_nonneg
  intro a ha
  split_ifs
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _
  · exact le_rfl

/-- The reciprocal characteristic polynomial with one coordinate omitted. -/
def excludedPolynomial {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Polynomial ℝ :=
  ∏ r ∈ Finset.univ.erase i, (1 - Polynomial.C (x r) * Polynomial.X)

private theorem geometric_mul_linear (a : ℝ) :
    (PowerSeries.mk fun k : ℕ => a ^ k) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
  simpa [PowerSeries.rescale_mk] using h

/-- Cancellation of the complementary factors in the complete homogeneous generating series. -/
theorem completeHomogeneous_generating_cancel {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∏ r, PowerSeries.mk fun k : ℕ => x r ^ k) *
      (excludedPolynomial x i : PowerSeries ℝ) =
        PowerSeries.mk (fun k : ℕ => x i ^ k) := by
  classical
  have he (r : Fin n) :
      ((1 - Polynomial.C (x r) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
        1 - PowerSeries.C (x r) * PowerSeries.X := by
    simp
  rw [excludedPolynomial, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]
  simp_rw [he]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp [geometric_mul_linear]

theorem excludedPolynomial_natDegree_lt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (excludedPolynomial x i).natDegree < n := by
  classical
  apply lt_of_le_of_lt (Polynomial.natDegree_prod_le ..)
  have h (r : Fin n) :
      (1 - Polynomial.C (x r) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_sub_le ..).trans
    exact max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans (by simp))
  have := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ.erase i) => h r)
  simpa using lt_of_le_of_lt this (by simpa using Nat.sub_lt (Fin.pos i) (by omega : 0 < 1))

private theorem coeff_mul_polynomial_finite (H : PowerSeries ℝ) (P : Polynomial ℝ)
    (n k : ℕ) (hP : P.natDegree < n) :
    PowerSeries.coeff k (H * (P : PowerSeries ℝ)) =
      ∑ j : Fin n, (if j.val ≤ k then PowerSeries.coeff (k - j.val) H else 0) *
        P.coeff j.val := by
  classical
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hP]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [Finset.mul_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_left_comm H, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp_all [mul_comm]

/-- The finite convolution that changes the complete homogeneous basis into powers. -/
theorem completeHomogeneous_excluded_convolution {n : ℕ} (x : Fin n → ℝ)
    (i : Fin n) (k : ℕ) :
    ∑ j : Fin n, completeHomogeneousInt x ((k : ℤ) - (j.val : ℤ)) *
      (excludedPolynomial x i).coeff j.val = x i ^ k := by
  have h := congrArg (PowerSeries.coeff k) (completeHomogeneous_generating_cancel x i)
  rw [coeff_mul_polynomial_finite _ _ n k (excludedPolynomial_natDegree_lt x i)] at h
  rw [PowerSeries.coeff_mk] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  unfold completeHomogeneousInt
  by_cases hjk : j.val ≤ k
  · have hz : (0 : ℤ) ≤ (k : ℤ) - (j.val : ℤ) := by omega
    simp only [hz, hjk, ite_true, Int.toNat_sub]
    exact completeHomogeneous_eq_coeff x _
  · simp [hjk]

/-- Complete homogeneous basis evaluated at arbitrary nonnegative integer degrees. -/
def homogeneousMatrix {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => completeHomogeneousInt x ((y i : ℤ) - (j.val : ℤ))

/-- Coefficients of the complementary reciprocal characteristic polynomials. -/
def excludedMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => (excludedPolynomial x i).coeff j.val

theorem homogeneousMatrix_mul_excludedMatrix {n : ℕ} (x : Fin n → ℝ)
    (y : Fin n → ℕ) :
    homogeneousMatrix x y * excludedMatrix x = Matrix.of (fun i j => x j ^ y i) := by
  ext i j
  exact completeHomogeneous_excluded_convolution x j (y i)

@[simp] theorem det_homogeneousMatrix_packed {n : ℕ} (x : Fin n → ℝ) :
    (homogeneousMatrix x (fun i => i.val)).det = 1 := by
  have htri : (homogeneousMatrix x (fun i => i.val)).IsLowerTriangular := by
    intro i j hij
    change completeHomogeneousInt x ((i.val : ℤ) - (j.val : ℤ)) = 0
    have hz : ¬(0 : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) := by
      have : i.val < j.val := hij
      omega
    exact ite_eq_right hz
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [homogeneousMatrix, completeHomogeneousInt]

/-- The complementary coefficient matrix has the Vandermonde determinant. -/
theorem det_excludedMatrix {n : ℕ} (x : Fin n → ℝ) :
    (excludedMatrix x).det = vandermonde x := by
  have h := congrArg Matrix.det (homogeneousMatrix_mul_excludedMatrix x (fun i => i.val))
  rw [Matrix.det_mul, det_homogeneousMatrix_packed, one_mul] at h
  exact h.trans (Matrix.det_transpose (Matrix.vandermonde x))

/-- Jacobi–Trudi's alternant identity for the exact complete homogeneous representative. -/
theorem homogeneousMatrix_alternant {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℕ) :
    (homogeneousMatrix x y).det * vandermonde x =
      (Matrix.of fun i j : Fin n => x i ^ y j).det := by
  have h := congrArg Matrix.det (homogeneousMatrix_mul_excludedMatrix x y)
  rw [Matrix.det_mul, det_excludedMatrix] at h
  exact h.trans (Matrix.det_transpose (Matrix.of fun i j : Fin n => x i ^ y j))

/-- The Schur representative multiplies the Vandermonde into the monomial alternant. -/
theorem schurAt_mul_vandermonde {n : ℕ} (x : Fin n → ℝ) (y : DChamber n) :
    schurAt x y * vandermonde x =
      (Matrix.of fun i j : Fin n => x i ^ y.val j).det :=
  homogeneousMatrix_alternant x y.val

/-- Factoring the scalar Poisson weights leaves the monomial alternant. -/
theorem det_poissonMass {n : ℕ} (x : Fin n → ℝ) (y : DChamber n) :
    (Matrix.of fun i j : Fin n => poissonMass (x i) (y.val j)).det =
      (∏ i, Real.exp (-x i)) / (∏ j, ((y.val j).factorial : ℝ)) *
        (schurAt x y * vandermonde x) := by
  classical
  have hmat : (Matrix.of fun i j : Fin n => poissonMass (x i) (y.val j)) =
      Matrix.of (fun i j : Fin n => Real.exp (-x i) *
        ((((y.val j).factorial : ℝ))⁻¹ * x i ^ y.val j)) := by
    ext i j
    simp only [Matrix.of_apply, poissonMass, div_eq_mul_inv]
    ring
  have hc := Matrix.det_mul_column (fun i => Real.exp (-x i))
    (Matrix.of fun i j => (((y.val j).factorial : ℝ))⁻¹ * x i ^ y.val j)
  have hr := Matrix.det_mul_row (fun j => (((y.val j).factorial : ℝ))⁻¹)
    (Matrix.of fun i j => x i ^ y.val j)
  simp only [Matrix.of_apply] at hc hr
  rw [hmat, hc, hr, ← schurAt_mul_vandermonde]
  rw [Finset.prod_inv_distrib]
  ring

/-- The boundary-safe polynomial mass agrees with equation (8) at every collision-free start. -/
theorem poissonLink_determinant : PoissonLinkDeterminant := by
  intro n x y hx
  rw [det_poissonMass]
  unfold poissonLinkMass
  have hx0 := vandermonde_ne_zero hx
  field_simp

/-- Dilation of the Vandermonde has degree `n.choose 2`. -/
theorem vandermonde_mul {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    vandermonde (fun i => s * x i) = s ^ degree n * vandermonde x := by
  have hsum : (∑ i : Fin n, i.val) = degree n := by
    calc
      (∑ i : Fin n, i.val) = ∑ i ∈ Finset.range n, i :=
        Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
      _ = degree n := by rw [Finset.sum_range_id, degree_eq]
  unfold vandermonde
  simp only [Matrix.vandermonde, mul_pow]
  have h := Matrix.det_mul_row (fun j : Fin n => s ^ j.val)
    (Matrix.of fun i j : Fin n => x i ^ j.val)
  simp only [Matrix.of_apply] at h
  rw [h, Finset.prod_pow_eq_pow_sum, hsum]


/-- The scaled polynomial representative agrees with equation (19). -/
theorem poissonLinkScaled_determinant : PoissonLinkScaledDeterminant := by
  intro n σ hσ x y hx
  have hs : (0 : ℝ) < σ := hσ
  have hcollision : CollisionFree (dilate σ x) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (hx hij) hs
  rw [poissonLink_determinant n (dilate σ x) y hcollision]
  change vandermonde (dReal y) / vandermonde (fun i => (σ : ℝ) * x.val i) * _ = _
  rw [vandermonde_mul]
  simp only [dilate]
  ring

end
end LeanGateway
