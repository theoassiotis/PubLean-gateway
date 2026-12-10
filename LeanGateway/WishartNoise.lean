import LeanGateway.WishartTransitionGenerator

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder MatrixOrder NNReal

namespace LeanGateway.WishartNoise

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {n : ℕ}

/-- One real or imaginary complex-matrix driver direction in the corrected noise. -/
def noiseDirection (R : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i j a * R + R * (Matrix.single i j a)ᴴ

def noiseCoefficient (R S : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (i j : Fin n) : ℝ :=
  (noiseDirection R a i j * S).trace.re

theorem trace_noiseDirection (R S : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.IsHermitian) (hS : S.IsHermitian) (a : ℂ) (i j : Fin n) :
    (noiseDirection R a i j * S).trace =
      a * (R * S) j i + star a * star ((R * S) j i) := by
  have hsecond : (R * (Matrix.single i j a)ᴴ * S).trace =
      ((Matrix.single i j a)ᴴ * (S * R)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm R, Matrix.mul_assoc]
  unfold noiseDirection
  rw [Matrix.add_mul, Matrix.trace_add, hsecond, Matrix.mul_assoc,
    Matrix.conjTranspose_single, Matrix.trace_single_mul, Matrix.trace_single_mul]
  have hRS : S * R = (R * S)ᴴ := by
    rw [Matrix.conjTranspose_mul, hS.eq, hR.eq]
  rw [hRS]
  simp only [smul_eq_mul, Matrix.conjTranspose_apply]

/-- A real matrix-coordinate driver has coefficient twice the real part of RS. -/
theorem noiseCoefficient_real (R S : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.IsHermitian) (hS : S.IsHermitian) (i j : Fin n) :
    noiseCoefficient R S 1 i j = 2 * ((R * S) j i).re := by
  rw [noiseCoefficient, trace_noiseDirection R S hR hS]
  simp only [star_one, one_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- An imaginary matrix-coordinate driver has coefficient minus twice the imaginary part. -/
theorem noiseCoefficient_imag (R S : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.IsHermitian) (hS : S.IsHermitian) (i j : Fin n) :
    noiseCoefficient R S Complex.I i j = -2 * ((R * S) j i).im := by
  rw [noiseCoefficient, trace_noiseDirection R S hR hS]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem trace_mul_conjTranspose_re (M : Matrix (Fin n) (Fin n) ℂ) :
    (M * Mᴴ).trace.re = ∑ i : Fin n, ∑ j : Fin n, ((M i j).re ^ 2 + (M i j).im ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The instantaneous quadratic-variation contraction of dW R + R dW†.
This is a finite algebraic generator-normalization identity, without a path claim. -/
theorem noise_quadratic_contraction (R S : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.IsHermitian) (hS : S.IsHermitian) :
    (∑ i : Fin n, ∑ j : Fin n, ((noiseCoefficient R S 1 i j) ^ 2 +
      (noiseCoefficient R S Complex.I i j) ^ 2)) / 2 =
        (((2 : ℝ) • (R * R)) * S * S).trace.re := by
  let M : Matrix (Fin n) (Fin n) ℂ := R * S
  let f : Fin n → Fin n → ℂ := fun i j => M i j
  have hGram : (M * Mᴴ).trace.re = ∑ i : Fin n, ∑ j : Fin n,
      ((f i j).re ^ 2 + (f i j).im ^ 2) := trace_mul_conjTranspose_re M
  have hReal (i j : Fin n) : noiseCoefficient R S 1 i j = 2 * (f j i).re :=
    noiseCoefficient_real R S hR hS i j
  have hImag (i j : Fin n) : noiseCoefficient R S Complex.I i j = -2 * (f j i).im :=
    noiseCoefficient_imag R S hR hS i j
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ((noiseCoefficient R S 1 i j) ^ 2 +
      (noiseCoefficient R S Complex.I i j) ^ 2)) =
      4 * (M * Mᴴ).trace.re := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, 4 * ((f j i).re ^ 2 + (f j i).im ^ 2) := by
        have hf : (fun i j : Fin n => (noiseCoefficient R S 1 i j) ^ 2 +
            (noiseCoefficient R S Complex.I i j) ^ 2) =
            (fun i j => 4 * ((f j i).re ^ 2 + (f j i).im ^ 2)) := by
          funext i j
          rw [hReal i j, hImag i j]
          ring
        simpa only using congrArg (fun (g : Fin n → Fin n → ℝ) => ∑ i : Fin n, ∑ j : Fin n, g i j) hf
      _ = _ := by
        rw [hGram]
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
  dsimp only [M] at hsum

  have htrace : (R * S * (R * S)ᴴ).trace = (R * R * S * S).trace := by
    rw [Matrix.conjTranspose_mul, hS.eq, hR.eq]
    calc
      _ = (R * S * S * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (R * S * S)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hsum, htrace]
  simp only [smul_mul_assoc, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Substituting X=2R² gives the corrected complex Wishart generator coefficient. -/
theorem noise_quadratic_contraction_eq_trace (R S X : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.IsHermitian) (hS : S.IsHermitian) (hX : X = (2 : ℝ) • (R * R)) :
    (∑ i : Fin n, ∑ j : Fin n, ((noiseCoefficient R S 1 i j) ^ 2 +
      (noiseCoefficient R S Complex.I i j) ^ 2)) / 2 = (X * S * S).trace.re := by
  rw [hX]
  exact noise_quadratic_contraction R S hR hS

open WishartAffine WishartBoundary WishartLaplaceUniqueness WishartGenerator

/-- The matrix coefficient `√(X/2)` on the whole closed PSD cone. -/
def correctedNoiseRoot (X : PSDCone n) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt ((1 / 2 : ℝ) • X.val)

theorem correctedNoiseRoot_isHermitian (X : PSDCone n) : (correctedNoiseRoot X).IsHermitian :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian

theorem sq_correctedNoiseRoot (X : PSDCone n) :
    (2 : ℝ) • (correctedNoiseRoot X * correctedNoiseRoot X) = X.val := by
  have hX : ((1 / 2 : ℝ) • X.val).PosSemidef := X.property.smul (by norm_num)
  unfold correctedNoiseRoot
  rw [← pow_two, CFC.sq_sqrt _ hX.nonneg, smul_smul]
  norm_num

/-- Half the quadratic variation of a matrix trace test for the corrected noise. -/
def traceNoiseVariation (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, ((noiseCoefficient (correctedNoiseRoot X) S 1 i j) ^ 2 +
    (noiseCoefficient (correctedNoiseRoot X) S Complex.I i j) ^ 2)) / 2

theorem traceNoiseVariation_eq (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : S.IsHermitian) : traceNoiseVariation X S = (X.val * S * S).trace.re :=
  noise_quadratic_contraction_eq_trace (correctedNoiseRoot X) S X.val
    (correctedNoiseRoot_isHermitian X) hS (sq_correctedNoiseRoot X).symm

/-- The actual critical matrix kernel has the generator of the corrected noise on Laplace tests. -/
theorem criticalMatrix_laplaceTest_generator_correctedNoise {β : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : S.PosSemidef) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ Y, laplaceTest S hS Y ∂criticalMatrixKernel hn hβ t.toNNReal X)
      ((traceNoiseVariation X S - shape β n * S.trace.re) *
        Real.exp (-(X.val * S).trace.re)) (Ici 0) 0 := by
  rw [traceNoiseVariation_eq X S hS.isHermitian]
  exact hasDerivWithinAt_criticalMatrix_laplaceTest hn hβ X S hS

/-- The stationary generator adds the trace term from the linear restoring drift. -/
theorem stationaryMatrix_laplaceTest_generator_correctedNoise {β : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (X : PSDCone n) (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : S.PosSemidef) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ Y, laplaceTest S hS Y ∂stationaryMatrixKernel hn hβ t.toNNReal X)
      ((traceNoiseVariation X S + (X.val * S).trace.re - shape β n * S.trace.re) *
        Real.exp (-(X.val * S).trace.re)) (Ici 0) 0 := by
  rw [traceNoiseVariation_eq X S hS.isHermitian]
  exact hasDerivWithinAt_stationaryMatrix_laplaceTest hn hβ X S hS

end

end LeanGateway.WishartNoise
