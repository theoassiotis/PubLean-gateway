module

public import LeanGateway.WishartAffine
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Filter Matrix Polynomial
open scoped Topology BigOperators

namespace LeanGateway.WishartGenerator

open WishartAffine

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The determinant's infinitesimal immigration coefficient is the ordinary complex trace. -/
theorem hasDerivAt_re_det_denominator_zero (S : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (denominator t S).det.re) S.trace.re 0 := by
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) := 1 + (Polynomial.X : Polynomial ℂ) • S.map Polynomial.C
  let p : Polynomial ℂ := M.det
  have heval (z : ℂ) : p.eval z = (1 + z • S).det := by
    change (Polynomial.evalRingHom z) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> simp [mul_comm]
  have hd : p.derivative.eval 0 = S.trace := Matrix.derivative_det_one_add_X_smul S
  have hp := p.hasDerivAt (0 : ℂ)
  rw [hd] at hp
  have hcomplex : HasDerivAt (fun z : ℂ => (1 + z • S).det) S.trace (0 : ℂ) := by
    simpa only [heval] using hp
  have hreal := hcomplex.real_of_complex
  convert hreal using 1
  exact funext fun t => by
    apply congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.det.re)
    ext i j
    simp [denominator, Complex.real_smul]

theorem continuousAt_denominator_inv_zero (S : Matrix (Fin n) (Fin n) ℂ) :
    ContinuousAt (fun t : ℝ => (denominator t S)⁻¹) 0 := by
  have hA : ContinuousAt Ring.inverse (denominator 0 S).det := by
    simp [denominator, Ring.inverse_eq_inv']
  have hD : ContinuousAt (fun t : ℝ => denominator t S) 0 := by
    unfold denominator
    fun_prop
  exact (continuousAt_matrix_inv (denominator 0 S) hA).comp
    (f := fun t : ℝ => denominator t S) hD

/-- A first-order resolvent identity, valid throughout the open invertible neighborhood of zero. -/
theorem riccati_eq_sub_resolvent (t : ℝ) (S : Matrix (Fin n) (Fin n) ℂ)
    (hD : (denominator t S).det ≠ 0) :
    riccati t S = S - t • (S * S * (denominator t S)⁻¹) := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => S * A)
    (Matrix.mul_nonsing_inv (denominator t S) (isUnit_iff_ne_zero.mpr hD))
  apply (eq_sub_iff_add_eq).mpr
  simpa only [denominator, riccati, add_mul, mul_add, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc] using h

theorem trace_riccati_eq_sub_resolvent (t : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ)
    (hD : (denominator t S).det ≠ 0) :
    (X * riccati t S).trace.re = (X * S).trace.re -
      t * (X * S * S * (denominator t S)⁻¹).trace.re := by
  rw [riccati_eq_sub_resolvent t S hD]
  simp only [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]

theorem hasDerivAt_trace_riccati_zero (X S : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (X * riccati t S).trace.re) (-(X * S * S).trace.re) 0 := by
  let G : ℝ → ℝ := fun t => (X * S * S * (denominator t S)⁻¹).trace.re
  have hInv := continuousAt_denominator_inv_zero S
  have hG : ContinuousAt G 0 := by
    dsimp only [G]
    fun_prop
  have hdet : ContinuousAt (fun t : ℝ => (denominator t S).det) 0 := by
    unfold denominator
    fun_prop
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, (denominator t S).det ≠ 0 :=
    hdet.eventually_ne (by simp [denominator])
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ => -G t) (𝓝[≠] 0) (𝓝 (-(X * S * S).trace.re)) := by
    have h : Tendsto (fun t : ℝ => -G t) (𝓝[≠] 0) (𝓝 (-G 0)) :=
      hG.neg.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G, denominator] using h
  apply hlim.congr'
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hD ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add, smul_eq_mul, trace_riccati_eq_sub_resolvent t X S hD, riccati_zero]
  dsimp only [G]
  field_simp
  ring

theorem hasDerivAt_prefactor_zero (a : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => prefactor a t S) (-a * S.trace.re) 0 := by
  have h := (hasDerivAt_re_det_denominator_zero S).rpow_const
    (p := -a) (Or.inl (by simp [denominator]))
  simpa [prefactor, denominator, mul_comm] using h

/-- The actual candidate transform has the complex-Wishart generator coefficient at time zero.
No positivity assumption is needed for this local matrix identity. -/
theorem hasDerivAt_laplace_time_zero (a : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => laplace a 1 t X S)
      (((X * S * S).trace.re - a * S.trace.re) * Real.exp (-(X * S).trace.re)) 0 := by
  have h := (hasDerivAt_prefactor_zero a S).mul
    (hasDerivAt_trace_riccati_zero X S).neg.exp
  convert h using 1 <;> simp [laplace, affineRiccati, prefactor, denominator] <;>
    first | rfl | ring

theorem deriv_laplace_time_zero (a : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) :
    deriv (fun t : ℝ => laplace a 1 t X S) 0 =
      ((X * S * S).trace.re - a * S.trace.re) * Real.exp (-(X * S).trace.re) :=
  (hasDerivAt_laplace_time_zero a X S).deriv

theorem laplace_eq_prefactor_trace (a u t : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) :
    laplace a u t X S = prefactor a t S * Real.exp (-(u * (X * riccati t S).trace.re)) := by
  simp only [laplace, affineRiccati, mul_smul_comm, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- The stationary clock adds the mean-reverting drift contribution `Re tr(X*S)`. -/
theorem hasDerivAt_laplace_stationary_zero (a : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => laplace a (Real.exp (-t)) (1 - Real.exp (-t)) X S)
      (((X * S * S).trace.re + (X * S).trace.re - a * S.trace.re) *
        Real.exp (-(X * S).trace.re)) 0 := by
  have hu : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have hv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    simpa using hu.const_sub 1
  have hP := (hasDerivAt_prefactor_zero a S).comp_of_eq (0 : ℝ) hv (by simp)
  have hT := (hasDerivAt_trace_riccati_zero X S).comp_of_eq (0 : ℝ) hv (by simp)
  have h := hP.mul (hu.mul hT).neg.exp
  have hfun : (fun t : ℝ => laplace a (Real.exp (-t)) (1 - Real.exp (-t)) X S) =
      (fun t : ℝ => prefactor a (1 - Real.exp (-t)) S) *
        (fun t : ℝ => Real.exp (-(Real.exp (-t) *
          (X * riccati (1 - Real.exp (-t)) S).trace.re))) := by
    funext t
    exact laplace_eq_prefactor_trace _ _ _ _ _
  rw [hfun]
  convert h using 1 <;>
    simp [Function.comp_def, prefactor, denominator]
  ring

theorem deriv_laplace_stationary_zero (a : ℝ) (X S : Matrix (Fin n) (Fin n) ℂ) :
    deriv (fun t : ℝ => laplace a (Real.exp (-t)) (1 - Real.exp (-t)) X S) 0 =
      ((X * S * S).trace.re + (X * S).trace.re - a * S.trace.re) *
        Real.exp (-(X * S).trace.re) :=
  (hasDerivAt_laplace_stationary_zero a X S).deriv

end

end LeanGateway.WishartGenerator
