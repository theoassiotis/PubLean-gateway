module

public import LeanGateway.WishartAffine
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace LeanGateway.WishartAffine

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

/-- Sylvester's determinant identity turns a non-Hermitian covariance denominator
into a positive-definite Hermitian matrix. -/
theorem covarianceDenominator_det_pos {Q S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) :
    0 < (covarianceDenominator Q S).det := by
  let R := CFC.sqrt S
  have hR : Rᴴ = R := (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  have hRR : R * R = S := by simpa only [pow_two] using CFC.sq_sqrt S hS.nonneg
  have hH : (1 + R * Q * R).PosDef := by
    have h := hQ.conjTranspose_mul_mul_same R
    rw [hR] at h
    exact Matrix.PosDef.one.add_posSemidef h
  have hdet : (covarianceDenominator Q S).det = (1 + R * Q * R).det := by
    rw [covarianceDenominator, ← hRR, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm (Q * R) R]
    simp only [Matrix.mul_assoc]
  rw [hdet]
  exact hH.det_pos

theorem covarianceDenominator_isUnit {Q S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) : IsUnit (covarianceDenominator Q S) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (covarianceDenominator_det_pos hQ hS).ne')

/-- Covariance Riccati maps preserve the entire PSD cone, including singular tests. -/
theorem covarianceRiccati_posSemidef {Q S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) : (covarianceRiccati Q S).PosSemidef := by
  let D := covarianceDenominator Q S
  have hu : IsUnit D := covarianceDenominator_isUnit hQ hS
  have hmid : S + Sᴴ * Q * S = Dᴴ * S := by
    simp only [D, covarianceDenominator, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hQ.isHermitian.eq, hS.isHermitian.eq, add_mul, one_mul]
  have h := (hS.add (hQ.conjTranspose_mul_mul_same S)).conjTranspose_mul_mul_same D⁻¹
  rw [hmid, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.conjTranspose_one, one_mul] at h
  exact h

/-- The covariance Riccati update decreases positive semidefinite tests in Loewner order. -/
theorem sub_covarianceRiccati_posSemidef {Q S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) : (S - covarianceRiccati Q S).PosSemidef := by
  let V := CFC.sqrt Q
  have hV : Vᴴ = V := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  have hVV : V * V = Q := by simpa only [pow_two] using CFC.sq_sqrt Q hQ.nonneg
  let H := 1 + V * S * V
  have hH : H.PosDef := by
    have h := hS.conjTranspose_mul_mul_same V
    rw [hV] at h
    exact Matrix.PosDef.one.add_posSemidef h
  let D := covarianceDenominator Q S
  have hD : IsUnit D := covarianceDenominator_isUnit hQ hS
  let B := V * S
  let P := Bᴴ * H⁻¹ * B
  have hP : P.PosSemidef := hH.inv.posSemidef.conjTranspose_mul_mul_same B
  have hBD : B * D = H * B := by
    simp only [B, D, H, covarianceDenominator, mul_add, mul_one, add_mul, one_mul, ← hVV, Matrix.mul_assoc]
  have hPD : P * D = S * Q * S := by
    simp only [P, Matrix.mul_assoc]
    rw [hBD, ← Matrix.mul_assoc H⁻¹ H,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit), one_mul]
    simp only [B, Matrix.conjTranspose_mul, hV, hS.isHermitian.eq, ← hVV, Matrix.mul_assoc]
  have hsol : (S - P) * D = S := by
    rw [sub_mul, hPD]
    simp only [D, covarianceDenominator, mul_add, mul_one, Matrix.mul_assoc]
    abel
  have hrep : S - P = covarianceRiccati Q S := by
    have h := congrArg (fun M => M * D⁻¹) hsol
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
      mul_one, covarianceRiccati, D] using h
  rw [← hrep, sub_sub_cancel]
  exact hP

/-- Positive determinant cocycles remain ordinary real multiplication after taking real parts. -/
theorem re_det_covarianceDenominator_cocycle {Q T S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hT : T.PosSemidef) (hS : S.PosSemidef) :
    (covarianceDenominator Q (covarianceRiccati T S)).det.re * (covarianceDenominator T S).det.re =
      (covarianceDenominator (Q + T) S).det.re := by
  have h := congrArg Complex.re
    (det_covarianceDenominator_cocycle Q T S (covarianceDenominator_isUnit hT hS))
  have him := (Complex.pos_iff.mp (covarianceDenominator_det_pos hQ (covarianceRiccati_posSemidef hT hS))).2
  simpa only [Complex.mul_re, ← him, zero_mul, sub_zero] using h

theorem covariance_prefactor_cocycle (a : ℝ) {Q T S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hT : T.PosSemidef) (hS : S.PosSemidef) :
    (covarianceDenominator Q (covarianceRiccati T S)).det.re ^ (-a) *
      (covarianceDenominator T S).det.re ^ (-a) =
      (covarianceDenominator (Q + T) S).det.re ^ (-a) := by
  rw [← Real.mul_rpow
    (Complex.pos_iff.mp (covarianceDenominator_det_pos hQ (covarianceRiccati_posSemidef hT hS))).1.le
    (Complex.pos_iff.mp (covarianceDenominator_det_pos hT hS)).1.le,
    re_det_covarianceDenominator_cocycle hQ hT hS]

/-- Exact covariance-addition cocycle for the full transform, valid for every real shape. -/
theorem covariance_laplace_cocycle (a : ℝ) (X : Matrix (Fin n) (Fin n) ℂ)
    {Q T S : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (hT : T.PosSemidef) (hS : S.PosSemidef) :
    (covarianceDenominator T S).det.re ^ (-a) *
      ((covarianceDenominator Q (covarianceRiccati T S)).det.re ^ (-a) *
        Real.exp (-(X * covarianceRiccati Q (covarianceRiccati T S)).trace.re)) =
      (covarianceDenominator (Q + T) S).det.re ^ (-a) *
        Real.exp (-(X * covarianceRiccati (Q + T) S).trace.re) := by
  rw [covarianceRiccati_add Q T S (covarianceDenominator_isUnit hT hS), ← mul_assoc,
    mul_comm ((covarianceDenominator T S).det.re ^ (-a)), covariance_prefactor_cocycle a hQ hT hS]

theorem coordinateCovariance_posSemidef {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    (coordinateCovariance t i).PosSemidef := by
  rw [coordinateCovariance, Matrix.single_eq_single_vecMulVec_single]
  apply Matrix.PosSemidef.smul _ ht
  simpa only [Pi.star_single, star_one] using
    Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ))

theorem posSemidef_list_sum (Qs : List (Matrix (Fin n) (Fin n) ℂ))
    (hQs : ∀ Q ∈ Qs, Q.PosSemidef) : Qs.sum.PosSemidef := by
  revert hQs
  induction Qs with
  | nil => intro _; exact Matrix.PosSemidef.zero
  | cons Q Qs ih =>
    intro hQs
    exact (hQs Q (by simp)).add (ih (fun T hT => hQs T (by simp [hT])))

/-- Any finite sequence of PSD covariance updates contracts to the sum of its covariances. -/
theorem covarianceRiccati_list_foldr (Qs : List (Matrix (Fin n) (Fin n) ℂ))
    (hQs : ∀ Q ∈ Qs, Q.PosSemidef) {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    Qs.foldr covarianceRiccati S = covarianceRiccati Qs.sum S := by
  revert hQs
  induction Qs with
  | nil => intro _; simp [covarianceRiccati, covarianceDenominator]
  | cons Q Qs ih =>
    intro hQs
    have htail : ∀ T ∈ Qs, T.PosSemidef := fun T hT => hQs T (by simp [hT])
    rw [List.foldr_cons, ih htail, List.sum_cons,
      covarianceRiccati_add Q Qs.sum S (covarianceDenominator_isUnit (posSemidef_list_sum Qs htail) hS)]

/-- Updating all coordinate covariances gives the scalar-covariance Riccati map. -/
theorem covarianceRiccati_coordinate_fold {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) :
    (List.ofFn (coordinateCovariance (n := n) t)).foldr covarianceRiccati S = riccati t S := by
  rw [covarianceRiccati_list_foldr _ (fun Q hQ => ?_) hS,
    List.sum_ofFn, sum_coordinateCovariance, covarianceRiccati_scalar]
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
  exact coordinateCovariance_posSemidef ht i


end
end LeanGateway.WishartAffine
