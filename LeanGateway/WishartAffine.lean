module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped ComplexOrder
open Matrix

namespace LeanGateway.WishartAffine

noncomputable section

variable {n : ℕ}

/-- Shape convention matching the gateway's scalar gamma parameter. -/
def shape (β : ℝ) (n : ℕ) : ℝ := β + n - 1

/-- The generalized rising factorial appearing in the positive Schur expansion
of the noncentral matrix-gamma density. It is defined for arbitrary row lengths. -/
def generalizedPochhammer (a : ℝ) (rows : Fin n → ℕ) : ℝ :=
  ∏ i, ∏ k ∈ Finset.range (rows i), (a - (i.val : ℝ) + (k : ℝ))

theorem shape_sub_index_pos {β : ℝ} (hβ : 0 < β) (i : Fin n) :
    0 < shape β n - (i.val : ℝ) := by
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr i.isLt
  unfold shape
  linarith

/-- All Schur-series denominator factors are strictly positive throughout β>0. -/
theorem generalizedPochhammer_shape_pos {β : ℝ} (hβ : 0 < β) (rows : Fin n → ℕ) :
    0 < generalizedPochhammer (shape β n) rows := by
  unfold generalizedPochhammer
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro k _
  exact add_pos_of_pos_of_nonneg (shape_sub_index_pos hβ i) (Nat.cast_nonneg k)

/-- The rotor drift removes exactly the eigenvalue repulsion, leaving the
matrix immigration parameter β+n−1. This is the scalar diagonal algebra
for the spectral angular construction. -/
theorem angular_drift_cancellation (β : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) :
    β + (∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j)) -
      (∑ j ∈ Finset.univ.erase i, (x i + x j) / (x i - x j)) = shape β n := by
  have hterm : ∀ j ∈ Finset.univ.erase i,
      2 * x i / (x i - x j) - (x i + x j) / (x i - x j) = 1 := by
    intro j hj
    have hd : x i - x j ≠ 0 := sub_ne_zero.mpr fun h =>
      (Finset.ne_of_mem_erase hj) (hx h).symm
    field_simp
    ring
  have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt i.isLt)
  calc
    _ = β + ∑ j ∈ Finset.univ.erase i,
        (2 * x i / (x i - x j) - (x i + x j) / (x i - x j)) := by
      rw [Finset.sum_sub_distrib]
      abel
    _ = β + ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
      congr 1
      exact Finset.sum_congr rfl hterm
    _ = shape β n := by
      simp [shape, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hn]
      ring

/-- The Itô correction for a finite family of skew-Hermitian angular noise directions. -/
def rotorDrift {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • ∑ u, A u * A u

theorem rotorDrift_isHermitian {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ u, (A u)ᴴ = -A u) :
    (rotorDrift A).IsHermitian := by
  unfold rotorDrift Matrix.IsHermitian
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, hA, neg_mul_neg]

/-- Algebraic preservation of U U*: the Itô drift and all quadratic
variations cancel for the unitary rotor equation. -/
theorem rotor_unitarity_drift {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ u, (A u)ᴴ = -A u) :
    rotorDrift A + (rotorDrift A)ᴴ + (∑ u, A u * (A u)ᴴ) = 0 := by
  rw [(rotorDrift_isHermitian A hA).eq]
  simp only [rotorDrift, hA, mul_neg, Finset.sum_neg_distrib, ← add_smul]
  norm_num

/-- Twice the angular conjugation drift is the sum of double commutators.
This identifies the exact second-order correction before evaluating eigenvalues. -/
theorem rotor_conjugation_drift_twice {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ u, (A u)ᴴ = -A u)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    (2 : ℝ) • (rotorDrift A * H + H * (rotorDrift A)ᴴ +
      ∑ u, A u * H * (A u)ᴴ) =
        ∑ u, (A u * (A u * H - H * A u) - (A u * H - H * A u) * A u) := by
  rw [(rotorDrift_isHermitian A hA).eq]
  simp only [rotorDrift, hA, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_add, Finset.smul_sum, smul_smul, Matrix.mul_assoc,
    mul_sub, sub_mul, mul_neg, Finset.sum_sub_distrib]
  norm_num
  simp only [two_smul ℝ, Finset.sum_add_distrib]
  abel

/-- The positive denominator in the complex Wishart affine transform. -/
def denominator (t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + t • S

/-- The matrix Riccati transform in the noncentral Wishart Laplace formula. -/
def riccati (t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  S * (denominator t S)⁻¹

theorem denominator_posDef {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    (denominator t S).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hS.smul ht)

theorem denominator_isUnit {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    IsUnit (denominator t S) :=
  (denominator_posDef ht hS).isUnit

theorem denominator_det_ne_zero {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    (denominator t S).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (denominator_isUnit ht hS)).ne_zero

theorem denominator_det_pos {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    0 < (denominator t S).det :=
  (denominator_posDef ht hS).det_pos

@[simp] theorem denominator_zero (S : Matrix (Fin n) (Fin n) ℂ) :
    denominator 0 S = 1 := by simp [denominator]

@[simp] theorem riccati_zero (S : Matrix (Fin n) (Fin n) ℂ) :
    riccati 0 S = S := by simp [riccati]

/-- The Riccati map preserves the whole positive semidefinite cone, including its boundary. -/
theorem riccati_posSemidef {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    (riccati t S).PosSemidef := by
  have hSq : (S * S).PosSemidef := by
    simpa only [hS.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self S
  have hQ := (hS.add (hSq.smul ht)).conjTranspose_mul_mul_same (denominator t S)⁻¹
  have hHerm := (denominator_posDef ht hS).inv.isHermitian
  have hQid : S + t • (S * S) = denominator t S * S := by
    simp only [denominator, add_mul, one_mul, smul_mul_assoc]
  rw [hHerm.eq, hQid, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (denominator_isUnit ht hS)),
    one_mul] at hQ
  exact hQ

/-- The Riccati transform is below its initial matrix in the Loewner order. -/
theorem sub_riccati_posSemidef {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    (S - riccati t S).PosSemidef := by
  have hQ := ((denominator_posDef ht hS).inv.posSemidef.conjTranspose_mul_mul_same S).smul ht
  rw [hS.isHermitian.eq] at hQ
  have hR : riccati t S + t • (S * (denominator t S)⁻¹ * S) = S := by
    have h := Matrix.nonsing_inv_mul (denominator t S)
      ((Matrix.isUnit_iff_isUnit_det _).mp (denominator_isUnit ht hS))
    have h' := congrArg (S * ·) h
    simpa only [denominator, mul_add, Matrix.mul_assoc, mul_one, mul_smul_comm,
      riccati] using h'
  have hEq : S - riccati t S = t • (S * (denominator t S)⁻¹ * S) := by
    exact (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hR)).symm
  rw [hEq]
  exact hQ

/-- The denominator cocycle, before cancellation. No eigenvalue simplicity is used. -/
theorem denominator_riccati_mul (s t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ht : IsUnit (denominator t S)) :
    denominator s (riccati t S) * denominator t S = denominator (s + t) S := by
  have ht' := (Matrix.isUnit_iff_isUnit_det _).mp ht
  change IsUnit (1 + t • S).det at ht'
  simp only [denominator, add_mul, one_mul, smul_mul_assoc, riccati,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ht', mul_one]
  simp only [add_smul]
  abel

/-- Factored denominator identity used to compose the determinant prefactors. -/
theorem denominator_riccati (s t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ht : IsUnit (denominator t S)) :
    denominator s (riccati t S) =
      denominator (s + t) S * (denominator t S)⁻¹ := by
  have ht' := (Matrix.isUnit_iff_isUnit_det _).mp ht
  rw [← denominator_riccati_mul s t S ht, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ht', mul_one]

/-- Determinant cocycle for the complex Wishart affine transform. -/
theorem det_denominator_cocycle (s t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ht : IsUnit (denominator t S)) :
    (denominator s (riccati t S)).det * (denominator t S).det =
      (denominator (s + t) S).det := by
  rw [← Matrix.det_mul, denominator_riccati_mul s t S ht]

/-- Riccati composition, the noncentral part of Chapman--Kolmogorov. -/
theorem riccati_add (s t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ)
    (ht : IsUnit (denominator t S)) :
    riccati s (riccati t S) = riccati (s + t) S := by
  let := ht.invertible
  have ht' := (Matrix.isUnit_iff_isUnit_det _).mp ht
  rw [riccati, denominator_riccati s t S ht, Matrix.mul_inv_rev,
    Matrix.inv_inv_of_invertible]
  simp only [riccati, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (denominator t S)⁻¹, Matrix.nonsing_inv_mul _ ht', one_mul]

/-- Real dilation commutes with the Riccati transform after the matching time change. -/
theorem riccati_smul (u t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    riccati t (u • S) = u • riccati (t * u) S := by
  simp only [riccati, denominator, smul_smul, smul_mul_assoc]

/-- The attenuated Riccati transform used for both the stationary and nonstationary laws. -/
def affineRiccati (u v : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := u • riccati v S

theorem affineRiccati_posSemidef {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    (affineRiccati u v S).PosSemidef :=
  (riccati_posSemidef hv hS).smul hu

/-- The two-parameter Riccati cocycle, with the order fixed by kernel composition. -/
theorem affineRiccati_comp (u v s t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ)
    (ht : IsUnit (denominator t S)) :
    affineRiccati u s (affineRiccati v t S) =
      affineRiccati (u * v) (s * v + t) S := by
  simp only [affineRiccati, riccati_smul, riccati_add _ _ _ ht, smul_smul]

/-- Inverting a nonzero real scalar matrix requires no spectral choices. -/
theorem inv_real_smul_one (c : ℝ) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = c⁻¹ • 1 := by
  apply Matrix.inv_eq_left_inv
  simp only [mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem denominator_scalar (t r : ℝ) :
    denominator t (r • (1 : Matrix (Fin n) (Fin n) ℂ)) = (1 + t * r) • 1 := by
  simp only [denominator, smul_smul, add_smul, one_smul]

theorem riccati_scalar (t r : ℝ) (hc : 1 + t * r ≠ 0) :
    riccati t (r • (1 : Matrix (Fin n) (Fin n) ℂ)) = (r / (1 + t * r)) • 1 := by
  rw [riccati, denominator_scalar, inv_real_smul_one _ hc]
  simp only [mul_smul_comm, mul_one, smul_smul, div_eq_mul_inv, mul_comm]

theorem re_det_denominator_scalar (t r : ℝ) :
    (denominator t (r • (1 : Matrix (Fin n) (Fin n) ℂ))).det.re = (1 + t * r) ^ n := by
  rw [denominator_scalar, Matrix.det_smul_of_tower]
  simp only [Fintype.card_fin, Matrix.det_one, Complex.real_smul, mul_one]
  norm_cast

/-- The corresponding two-parameter determinant cocycle. -/
theorem det_denominator_affine_cocycle (v s t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) (ht : IsUnit (denominator t S)) :
    (denominator s (affineRiccati v t S)).det * (denominator t S).det =
      (denominator (s * v + t) S).det := by
  have h : denominator s (affineRiccati v t S) = denominator (s * v) (riccati t S) := by
    simp only [denominator, affineRiccati, smul_smul]
  rw [h, det_denominator_cocycle _ _ _ ht]

/-- The determinant factor in the Laplace transform, written as a real power. -/
def prefactor (a t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((denominator t S).det.re) ^ (-a)

/-- Positivity makes the complex determinant cocycle an ordinary real identity. -/
theorem re_det_denominator_affine_cocycle (v s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    (denominator s (affineRiccati v t S)).det.re * (denominator t S).det.re =
      (denominator (s * v + t) S).det.re := by
  have h := congrArg Complex.re
    (det_denominator_affine_cocycle v s t S (denominator_isUnit ht hS))
  have him := (Complex.pos_iff.mp
    (denominator_det_pos hs (affineRiccati_posSemidef hv ht hS))).2
  simpa only [Complex.mul_re, ← him, zero_mul, sub_zero] using h

/-- The determinant powers compose for every real shape, without an integer restriction. -/
theorem prefactor_cocycle (a v s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    prefactor a s (affineRiccati v t S) * prefactor a t S =
      prefactor a (s * v + t) S := by
  have h₁ := (Complex.pos_iff.mp
    (denominator_det_pos hs (affineRiccati_posSemidef hv ht hS))).1.le
  have h₂ := (Complex.pos_iff.mp (denominator_det_pos ht hS)).1.le
  rw [prefactor, prefactor, prefactor, ← Real.mul_rpow h₁ h₂,
    re_det_denominator_affine_cocycle v s t hs ht hv S hS]

/-- Candidate Laplace transform for the full-range complex Wishart transition. -/
def laplace (a u t : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  prefactor a t S * Real.exp (-(X * affineRiccati u t S).trace.re)

/-- Scalar positive tests reduce the matrix transform to a function of the
trace, the quantity controlling tightness at repeated-eigenvalue starts. -/
theorem laplace_scalar (a u t r : ℝ) (hc : 1 + t * r ≠ 0)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    laplace a u t X (r • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 + t * r) ^ n) ^ (-a) *
        Real.exp (-(u * (r / (1 + t * r)) * X.trace.re)) := by
  simp only [laplace, prefactor, re_det_denominator_scalar, affineRiccati,
    riccati_scalar t r hc, smul_smul, mul_smul_comm, mul_one, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Pointwise affine-transform identity underlying Chapman--Kolmogorov.
The analytic construction of a probability kernel with this transform is separate. -/
theorem laplace_cocycle (a u v s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (X S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    prefactor a t S * laplace a u s X (affineRiccati v t S) =
      laplace a (u * v) (s * v + t) X S := by
  simp only [laplace, affineRiccati_comp _ _ _ _ _ (denominator_isUnit ht hS)]
  rw [← mul_assoc, mul_comm (prefactor a t S), prefactor_cocycle a v s t hs ht hv S hS]

/-- Denominator for a matrix covariance parameter. This allows exact splitting
into coordinate rank-one covariance steps. -/
def covarianceDenominator (Q S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := 1 + Q * S

def covarianceRiccati (Q S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := S * (covarianceDenominator Q S)⁻¹

/-- Covariance increments add without a commutativity hypothesis. -/
theorem covarianceDenominator_cocycle (Q T S : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit (covarianceDenominator T S)) :
    covarianceDenominator Q (covarianceRiccati T S) * covarianceDenominator T S =
      covarianceDenominator (Q + T) S := by
  have hT' := (Matrix.isUnit_iff_isUnit_det _).mp hT
  change IsUnit (1 + T * S).det at hT'
  simp only [covarianceDenominator, covarianceRiccati, add_mul, one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT', mul_one]
  abel

theorem covarianceDenominator_factor (Q T S : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit (covarianceDenominator T S)) :
    covarianceDenominator Q (covarianceRiccati T S) =
      covarianceDenominator (Q + T) S * (covarianceDenominator T S)⁻¹ := by
  rw [← covarianceDenominator_cocycle Q T S hT, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT), mul_one]

theorem covarianceRiccati_add (Q T S : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit (covarianceDenominator T S)) :
    covarianceRiccati Q (covarianceRiccati T S) = covarianceRiccati (Q + T) S := by
  let := hT.invertible
  rw [covarianceRiccati, covarianceDenominator_factor Q T S hT, Matrix.mul_inv_rev,
    Matrix.inv_inv_of_invertible]
  simp only [covarianceRiccati, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (covarianceDenominator T S)⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hT), one_mul]

theorem det_covarianceDenominator_cocycle (Q T S : Matrix (Fin n) (Fin n) ℂ)
    (hT : IsUnit (covarianceDenominator T S)) :
    (covarianceDenominator Q (covarianceRiccati T S)).det *
      (covarianceDenominator T S).det = (covarianceDenominator (Q + T) S).det := by
  rw [← Matrix.det_mul, covarianceDenominator_cocycle Q T S hT]

@[simp] theorem covarianceDenominator_scalar (t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    covarianceDenominator (t • 1) S = denominator t S := by
  simp only [covarianceDenominator, denominator, smul_mul_assoc, one_mul]

@[simp] theorem covarianceRiccati_scalar (t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    covarianceRiccati (t • 1) S = riccati t S := by
  simp only [covarianceRiccati, covarianceDenominator_scalar, riccati]

def coordinateCovariance (t : ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  t • Matrix.single i i 1

/-- One step along every coordinate adds up to the desired scalar covariance. -/
theorem sum_coordinateCovariance (t : ℝ) :
    (∑ i, coordinateCovariance t i : Matrix (Fin n) (Fin n) ℂ) = t • 1 := by
  simp only [coordinateCovariance, ← Finset.smul_sum, Matrix.sum_single_one]

theorem coordinateCovariance_mul (t : ℝ) (i : Fin n) (S : Matrix (Fin n) (Fin n) ℂ) :
    coordinateCovariance t i * S =
      Matrix.vecMulVec (t • Pi.single i 1) (S.row i) := by
  rw [coordinateCovariance, smul_mul_assoc, Matrix.single_eq_single_vecMulVec_single,
    Matrix.vecMulVec_mul, Matrix.single_one_vecMul, Matrix.smul_vecMulVec]

theorem det_covarianceDenominator_coordinate (t : ℝ) (i : Fin n)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    (covarianceDenominator (coordinateCovariance t i) S).det =
      1 + (t : ℂ) * S i i := by
  rw [covarianceDenominator, coordinateCovariance_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct_smul, dotProduct_single, Matrix.row_apply, mul_one, Complex.real_smul]

theorem covarianceDenominator_coordinate_isUnit {t : ℝ} (ht : 0 ≤ t) (i : Fin n)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    IsUnit (covarianceDenominator (coordinateCovariance t i) S) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [det_covarianceDenominator_coordinate]
  exact (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℂ) < 1)
    (mul_nonneg (Complex.zero_le_real.mpr ht) hS.diag_nonneg)).ne'

/-- Rank-one Sherman--Morrison inverse, with no regularity restriction on the vectors. -/
theorem inv_one_add_rankOne (u v : Fin n → ℂ) (hc : 1 + v ⬝ᵥ u ≠ 0) :
    (1 + Matrix.vecMulVec u v)⁻¹ =
      1 - (1 + v ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u v := by
  apply Matrix.inv_eq_left_inv
  have hP : Matrix.vecMulVec u v * Matrix.vecMulVec u v =
      (v ⬝ᵥ u) • Matrix.vecMulVec u v := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hP, smul_smul, ← add_smul]
  have hCoeff : (1 + v ⬝ᵥ u)⁻¹ + (1 + v ⬝ᵥ u)⁻¹ * (v ⬝ᵥ u) = 1 := by
    calc
      _ = (1 + v ⬝ᵥ u)⁻¹ * (1 + v ⬝ᵥ u) := by ring
      _ = 1 := inv_mul_cancel₀ hc
  rw [hCoeff, one_smul, add_sub_cancel_right]

theorem covarianceRiccati_coordinate (t : ℝ) (i : Fin n)
    (S : Matrix (Fin n) (Fin n) ℂ) (hc : 1 + (t : ℂ) * S i i ≠ 0) :
    covarianceRiccati (coordinateCovariance t i) S =
      S - (1 + (t : ℂ) * S i i)⁻¹ • (S * coordinateCovariance t i * S) := by
  have hd : 1 + S.row i ⬝ᵥ (t • Pi.single i 1) = 1 + (t : ℂ) * S i i := by
    simp only [dotProduct_smul, dotProduct_single, Matrix.row_apply, mul_one, Complex.real_smul]
  rw [covarianceRiccati, covarianceDenominator, coordinateCovariance_mul,
    inv_one_add_rankOne _ _ (hd ▸ hc)]
  rw [hd, mul_sub, mul_one, mul_smul_comm, ← coordinateCovariance_mul, Matrix.mul_assoc]

end

end LeanGateway.WishartAffine
