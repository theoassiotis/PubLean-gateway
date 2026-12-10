module

public import LeanGateway.Chamber
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace LeanGateway

noncomputable section

/-- The Vandermonde degree `n(n−1)/2`. -/
def degree (n : ℕ) : ℕ := n.choose 2

theorem degree_eq (n : ℕ) : degree n = n * (n - 1) / 2 :=
  Nat.choose_two_right n

def poissonMass (x : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-x) * x ^ k / (k.factorial : ℝ)

/-- Positive-half-line representative of a unit-scale gamma density. -/
def gammaDensity (a x : ℝ) : ℝ :=
  if 0 < x then x ^ (a - 1) * Real.exp (-x) / Real.Gamma a else 0

/-- Complete homogeneous symmetric polynomial of degree `k`, evaluated at `x`. -/
def completeHomogeneous {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ a : Fin n → Fin (k + 1),
    if (∑ i, (a i).val) = k then ∏ i, x i ^ (a i).val else 0

def completeHomogeneousInt {n : ℕ} (x : Fin n → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then completeHomogeneous x k.toNat else 0

/-- Jacobi–Trudi polynomial for the partition encoded by increasing particle sites `y`. -/
def schurAt {n : ℕ} (x : Fin n → ℝ) (y : DChamber n) : ℝ :=
  (Matrix.of fun i j : Fin n =>
    completeHomogeneousInt x ((y.val i : ℤ) - (j.val : ℤ))).det

/-- Global representative of (8), stated polynomially at collisions. -/
def poissonLinkMass {n : ℕ} (x : CChamber n) (y : DChamber n) : ℝ :=
  vandermonde (dReal y) * schurAt x.val y *
    (∏ i, Real.exp (-x.val i)) / ∏ j, ((y.val j).factorial : ℝ)

theorem continuous_completeHomogeneous {n : ℕ} (k : ℕ) :
    Continuous (fun x : Fin n → ℝ => completeHomogeneous x k) := by
  unfold completeHomogeneous
  refine continuous_finsetSum _ fun a _ => ?_
  split
  · exact continuous_finsetProd _ fun i _ => (continuous_apply i).pow _
  · exact continuous_const

theorem continuous_completeHomogeneousInt {n : ℕ} (k : ℤ) :
    Continuous (fun x : Fin n → ℝ => completeHomogeneousInt x k) := by
  unfold completeHomogeneousInt
  split
  · exact continuous_completeHomogeneous k.toNat
  · exact continuous_const

theorem continuous_schurAt {n : ℕ} (y : DChamber n) :
    Continuous (fun x => schurAt x y) := by
  unfold schurAt
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => continuous_completeHomogeneousInt _

theorem continuous_poissonLinkMass {n : ℕ} (y : DChamber n) :
    Continuous (fun x => poissonLinkMass x y) := by
  unfold poissonLinkMass
  refine ((continuous_const.mul ((continuous_schurAt y).comp continuous_subtype_val)).mul
    (continuous_finsetProd _ fun i _ => Real.continuous_exp.comp ?_)).div_const _
  exact ((continuous_apply i).comp continuous_subtype_val).neg

theorem measurable_poissonLinkMass {n : ℕ} :
    Measurable (Function.uncurry
      (fun (x : CChamber n) (y : DChamber n) => ENNReal.ofReal (poissonLinkMass x y))) :=
  measurable_from_prod_countable_left fun y =>
    ENNReal.measurable_ofReal.comp (continuous_poissonLinkMass y).measurable

def poissonLink (n : ℕ) : Kernel (CChamber n) (DChamber n) :=
  (Kernel.const (CChamber n) (Measure.count : Measure (DChamber n))).withDensity
    (fun x y => ENNReal.ofReal (poissonLinkMass x y))

theorem poissonLink_apply {n : ℕ} (x : CChamber n) :
    poissonLink n x = (Measure.count : Measure (DChamber n)).withDensity
      (fun y => ENNReal.ofReal (poissonLinkMass x y)) :=
  Kernel.withDensity_apply _ measurable_poissonLinkMass x

def dilationKernel (n : ℕ) (u : ℝ≥0) : Kernel (CChamber n) (CChamber n) :=
  Kernel.deterministic (dilate u) (continuous_dilate u).measurable

/-- Equation (19), including its value from the polynomial formula at collisions. -/
def poissonLinkScaled (n : ℕ) (σ : ℝ≥0) : Kernel (CChamber n) (DChamber n) :=
  poissonLink n ∘ₖ dilationKernel n σ

/-- Equation (9) on the closed chamber, with gamma rows indexed by particle sites. -/
def gammaLinkDensity {n : ℕ} (β : ℝ) (y : DChamber n) (x : CChamber n) : ℝ :=
  vandermonde x.val / vandermonde (dReal y) *
    (Matrix.of fun i j : Fin n => gammaDensity ((y.val i : ℝ) + β) (x.val j)).det

def gammaLink (n : ℕ) (β : ℝ) : Kernel (DChamber n) (CChamber n) :=
  Kernel.ofFunOfCountable fun y =>
    (chamberVolume n).withDensity (fun x => ENNReal.ofReal (gammaLinkDensity β y x))

/-- The Lebesgue-density formula at shape zero loses the atomic mass when a site is zero. -/
theorem gammaLink_zero_of_zero_site {n : ℕ} (y : DChamber n) (i : Fin n)
    (hi : y.val i = 0) : gammaLink n 0 y = 0 := by
  change (chamberVolume n).withDensity (fun x => ENNReal.ofReal (gammaLinkDensity 0 y x)) = 0
  have h : ∀ x : CChamber n, gammaLinkDensity 0 y x = 0 := by
    intro x
    have hrow : ∀ j : Fin n,
        (Matrix.of fun a b : Fin n => gammaDensity ((y.val a : ℝ) + 0) (x.val b)) i j = 0 := by
      intro j
      simp [Matrix.of_apply, hi, gammaDensity, Real.Gamma_zero]
    unfold gammaLinkDensity
    rw [Matrix.det_eq_zero_of_row_eq_zero i hrow, mul_zero]
  simp only [h, ENNReal.ofReal_zero]
  exact withDensity_zero

/-- The unmodified density from (9) fails to be Markov at the printed endpoint. -/
theorem not_markov_gammaLink_zero_dim_one : ¬ IsMarkovKernel (gammaLink 1 0) := by
  intro h
  let y : DChamber 1 := ⟨fun _ => 0, Subsingleton.strictMono _⟩
  have hy := (h.isProbabilityMeasure y).measure_univ
  rw [gammaLink_zero_of_zero_site y 0 rfl] at hy
  simp at hy

/-- Scalar positive-time transition density with conditional mean `u*x + β*v`. -/
def affineGammaDensity (β : ℝ) (u v : ℝ≥0) (x y : ℝ) : ℝ :=
  ∑' k : ℕ, poissonMass (((u / v : ℝ≥0) : ℝ) * x) k *
    gammaDensity ((k : ℝ) + β) (y / (v : ℝ)) / (v : ℝ)

/-- Closed-chamber transition obtained by applying (19), (9), and a spatial dilation. -/
def continuousAffine (n : ℕ) (β : ℝ) (u v : ℝ≥0) :
    Kernel (CChamber n) (CChamber n) :=
  dilationKernel n v ∘ₖ gammaLink n β ∘ₖ poissonLinkScaled n (u / v)

def nonstationaryC (n : ℕ) (β : ℝ) (t : ℝ≥0) : Kernel (CChamber n) (CChamber n) :=
  if t = 0 then Kernel.id else continuousAffine n β 1 t

def decay (t : ℝ≥0) : ℝ≥0 := ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le⟩

def stationaryC (n : ℕ) (β : ℝ) (t : ℝ≥0) : Kernel (CChamber n) (CChamber n) :=
  if t = 0 then Kernel.id else continuousAffine n β (decay t) (1 - decay t)

def binomialMass (p : ℝ) (a k : ℕ) : ℝ :=
  if k ≤ a then (a.choose k : ℝ) * p ^ k * (1 - p) ^ (a - k) else 0

/-- Negative binomial law mixed by a unit-scale gamma law and Poisson scale `d`. -/
def negativeBinomialMass (β d : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (β + (m : ℝ)) / (Real.Gamma β * (m.factorial : ℝ)) *
    d ^ m / (1 + d) ^ (β + (m : ℝ))

/-- Scalar transition of the linear birth-death chain, via binomial thinning and shifted NB. -/
def affineDiscreteMass (β : ℝ) (u d : ℝ≥0) (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (min a b + 1),
    binomialMass ((u : ℝ) / (1 + (d : ℝ))) a k *
      negativeBinomialMass (β + (k : ℝ)) d (b - k)

def discreteAffineDensity {n : ℕ} (β : ℝ) (u d : ℝ≥0) (x y : DChamber n) : ℝ :=
  ((u : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y) / vandermonde (dReal x) *
    (Matrix.of fun i j : Fin n => affineDiscreteMass β u d (x.val i) (y.val j)).det

def discreteAffine (n : ℕ) (β : ℝ) (u d : ℝ≥0) : Kernel (DChamber n) (DChamber n) :=
  Kernel.ofFunOfCountable fun x =>
    (Measure.count : Measure (DChamber n)).withDensity
      (fun y => ENNReal.ofReal (discreteAffineDensity β u d x y))

def nonstationaryD (n : ℕ) (β : ℝ) (t : ℝ≥0) : Kernel (DChamber n) (DChamber n) :=
  if t = 0 then Kernel.id else discreteAffine n β 1 t

def stationaryD (n : ℕ) (β : ℝ) (σ t : ℝ≥0) : Kernel (DChamber n) (DChamber n) :=
  if t = 0 then Kernel.id else discreteAffine n β (decay t) (σ * (1 - decay t))

def laguerreUnnormalized (n : ℕ) (β : ℝ) : Measure (CChamber n) :=
  (chamberVolume n).withDensity fun x => ENNReal.ofReal
    (vandermonde x.val ^ 2 * ∏ i, gammaDensity β (x.val i))

def meixnerUnnormalized (n : ℕ) (β : ℝ) (σ : ℝ≥0) : Measure (DChamber n) :=
  (Measure.count : Measure (DChamber n)).withDensity fun y => ENNReal.ofReal
    (vandermonde (dReal y) ^ 2 * ∏ i, negativeBinomialMass β σ (y.val i))

def normalize {α : Type*} [MeasurableSpace α] (μ : Measure α) : Measure α :=
  (μ Set.univ)⁻¹ • μ

/-- Equation (21) as a probability density on ordered eigenvalues. -/
def laguerre (n : ℕ) (β : ℝ) : Measure (CChamber n) :=
  normalize (laguerreUnnormalized n β)

/-- Equation (22) on increasing particle sites. -/
def meixner (n : ℕ) (β : ℝ) (σ : ℝ≥0) : Measure (DChamber n) :=
  normalize (meixnerUnnormalized n β σ)

end

end LeanGateway
