module

public import LeanGateway.PoissonAlgebra
public import LeanGateway.ScalarLaws
public import LeanGateway.AlternantPositivity
public import LeanGateway.PGF
public import DetStructures.Intertwining.CauchyBinet
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Kernel.Composition.CompMap

@[expose] public section

namespace LeanGateway

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ZeroAtInfty BoundedContinuousFunction
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Falling factorial polynomials have the same evaluation determinant as monomials. -/
theorem det_descFactorial {n : ℕ} (y : DChamber n) :
    (Matrix.of fun i j : Fin n => ((y.val i).descFactorial j.val : ℝ)).det =
      vandermonde (dReal y) := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (dReal y)
    (fun j : Fin n => descPochhammer ℝ j.val)
    (fun j => by simp) (fun j => monic_descPochhammer ℝ j.val)
  simpa only [descPochhammer_eval_eq_descFactorial, dReal, vandermonde] using h.symm

/-- Countable Cauchy–Binet normalizes the forward link away from collisions. -/
theorem hasSum_poissonLinkMass_of_collisionFree {n : ℕ} (x : CChamber n)
    (hx : CollisionFree x) :
    HasSum (poissonLinkMass x) 1 := by
  have hnonneg := poissonLinkMass_nonneg x
  let A : Matrix (Fin n) ℕ ℝ := fun i k => poissonMass (x.val i) k
  let B : Matrix ℕ (Fin n) ℝ := fun k j => (k.descFactorial j.val : ℝ)
  have hentry (i j : Fin n) : HasSum (fun k => A i k * B k j)
      (Matrix.vandermonde x.val i j) := hasSum_poissonMass_descFactorial (x.val i) j.val
  have hweight (y : DChamber n) :
      (Matrix.of fun i j : Fin n => A i (y.val j)).det *
        (Matrix.of fun i j : Fin n => B (y.val i) j).det =
          vandermonde x.val * poissonLinkMass x y := by
    rw [show (Matrix.of fun i j : Fin n => B (y.val i) j).det =
      vandermonde (dReal y) from det_descFactorial y]
    rw [poissonLink_determinant n x y hx]
    have hx0 := vandermonde_ne_zero hx
    field_simp
    exact mul_comm _ _
  have hnon (y : DChamber n) :
      0 ≤ (Matrix.of fun i j : Fin n => A i (y.val j)).det *
        (Matrix.of fun i j : Fin n => B (y.val i) j).det := by
    rw [hweight]
    have hv : 0 ≤ vandermonde x.val := by
      rw [vandermonde, Matrix.det_vandermonde]
      exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (le_of_lt (hx (Finset.mem_Ioi.mp hj)))
    exact mul_nonneg hv (hnonneg y)
  have h := DetStructures.KM.CountableCauchyBinet.determinant_comp A B
    (Matrix.vandermonde x.val) hentry hnon
  simp only [hweight] at h
  have hx0 := vandermonde_ne_zero hx
  change HasSum (fun y => vandermonde x.val * poissonLinkMass x y) (vandermonde x.val) at h
  simpa only [← mul_assoc, inv_mul_cancel₀ hx0, one_mul] using
    h.mul_left (vandermonde x.val)⁻¹

/-- The nonnegative polynomial degree of the Schur mass at particle sites `y`. -/
def siteDegree {n : ℕ} (y : DChamber n) : ℕ := (∑ i, y.val i) - degree n

theorem site_index_le {n : ℕ} (y : DChamber n) (i : Fin n) : i.val ≤ y.val i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi := y.property (Fin.castSucc_lt_succ (i := i))
      change i.val + 1 ≤ y.val i.succ
      change i.val ≤ y.val i.castSucc at ih
      omega

theorem degree_le_sum_sites {n : ℕ} (y : DChamber n) : degree n ≤ ∑ i, y.val i := by
  calc
    degree n = ∑ i : Fin n, i.val := by
      rw [degree_eq, ← Finset.sum_range_id]
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => site_index_le y i

theorem siteDegree_add_degree {n : ℕ} (y : DChamber n) :
    siteDegree y + degree n = ∑ i, y.val i := Nat.sub_add_cancel (degree_le_sum_sites y)

/-- Homogeneity of the polynomial representative away from the Vandermonde zero set. -/
theorem schurAt_mul_of_collisionFree {n : ℕ} (x : CChamber n) (hx : CollisionFree x)
    (y : DChamber n) {r : ℝ} (hr : 0 < r) :
    schurAt (fun i => r * x.val i) y = r ^ siteDegree y * schurAt x.val y := by
  have h := schurAt_mul_vandermonde (fun i => r * x.val i) y
  have hdet := Matrix.det_mul_row (fun j : Fin n => r ^ y.val j)
    (Matrix.of fun i j : Fin n => x.val i ^ y.val j)
  simp only [Matrix.of_apply] at hdet
  simp only [mul_pow] at h
  rw [hdet, Finset.prod_pow_eq_pow_sum, ← schurAt_mul_vandermonde,
    vandermonde_mul, ← siteDegree_add_degree y, pow_add] at h
  have hx0 := vandermonde_ne_zero hx
  have hr0 : r ^ degree n ≠ 0 := pow_ne_zero _ hr.ne'
  apply (mul_right_cancel₀ hx0)
  apply (mul_right_cancel₀ hr0)
  linear_combination h

/-- The scalar degree is the shifted total number of particles. -/
theorem poissonLinkMass_dilate_of_collisionFree {n : ℕ} (x : CChamber n)
    (hx : CollisionFree x) (y : DChamber n) (r : ℝ≥0) (hr : 0 < r) :
    poissonLinkMass (dilate r x) y =
      Real.exp ((1 - (r : ℝ)) * (∑ i, x.val i)) * (r : ℝ) ^ siteDegree y *
        poissonLinkMass x y := by
  have hr' : (0 : ℝ) < r := hr
  unfold poissonLinkMass
  rw [show (dilate r x).val = (fun i => (r : ℝ) * x.val i) from rfl,
    schurAt_mul_of_collisionFree x hx y hr']
  have hexp : (∏ i, Real.exp (-((r : ℝ) * x.val i))) =
      Real.exp ((1 - (r : ℝ)) * (∑ i, x.val i)) * ∏ i, Real.exp (-x.val i) := by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hexp]
  ring

/-- Every fixed total degree contains only finitely many increasing particle sites. -/
def degreeSlice (n k : ℕ) : Finset (DChamber n) :=
  (DetStructures.KM.CountableCauchyBinet.box n (k + degree n + 1)).filter
    (fun y => siteDegree y = k)

@[simp] theorem mem_degreeSlice {n k : ℕ} (y : DChamber n) :
    y ∈ degreeSlice n k ↔ siteDegree y = k := by
  classical
  simp only [degreeSlice, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hy
    refine ⟨DetStructures.KM.CountableCauchyBinet.mem_box y |>.mpr ?_, hy⟩
    intro i
    have hsum := Finset.single_le_sum (s := Finset.univ) (f := fun i => y.val i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := siteDegree_add_degree y
    omega

/-- The finite total-degree coefficient of the forward link. -/
def degreeMass {n : ℕ} (x : CChamber n) (k : ℕ) : ℝ :=
  ∑ y ∈ degreeSlice n k, poissonLinkMass x y

theorem continuous_degreeMass {n : ℕ} (k : ℕ) : Continuous (fun x : CChamber n => degreeMass x k) :=
  continuous_finsetSum _ fun y _ => continuous_poissonLinkMass y

private theorem tsum_siteDegree_fiber {n : ℕ} (f : DChamber n → ℝ) (k : ℕ) :
    (∑' y : siteDegree ⁻¹' {k}, f y.val) = ∑ y ∈ degreeSlice n k, f y := by
  classical
  rw [tsum_subtype]
  rw [tsum_eq_sum (s := degreeSlice n k)]
  · apply Finset.sum_congr rfl
    intro y hy
    exact Set.indicator_of_mem (show y ∈ siteDegree ⁻¹' {k} from mem_degreeSlice y |>.mp hy) f
  · intro y hy
    exact Set.indicator_of_notMem (show y ∉ siteDegree ⁻¹' {k} from fun h => hy (mem_degreeSlice y |>.mpr h)) f

/-- Grouping the interior normalization into finite total-degree coefficients. -/
theorem hasSum_degreeMass_of_collisionFree {n : ℕ} (x : CChamber n) (hx : CollisionFree x) :
    HasSum (degreeMass x) 1 := by
  have h := (hasSum_poissonLinkMass_of_collisionFree x hx).tsum_fiberwise siteDegree
  convert h using 1
  funext k
  exact (tsum_siteDegree_fiber (poissonLinkMass x) k).symm

/-- The shifted-total probability generating function, at collision-free starts. -/
theorem hasSum_poissonLinkMass_mul_pow_siteDegree_of_collisionFree {n : ℕ}
    (x : CChamber n) (hx : CollisionFree x) {r : ℝ} (hr : 0 < r) :
    HasSum (fun y => poissonLinkMass x y * r ^ siteDegree y)
      (Real.exp ((r - 1) * ∑ i, x.val i)) := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : 0 < r' := hr
  have hx' : CollisionFree (dilate r' x) := fun i j hij =>
    mul_lt_mul_of_pos_left (hx hij) hr
  have h := hasSum_poissonLinkMass_of_collisionFree (dilate r' x) hx'
  have hscale := h.mul_left (Real.exp ((r - 1) * ∑ i, x.val i))
  convert hscale using 1
  · funext y
    rw [poissonLinkMass_dilate_of_collisionFree x hx y r' hr']
    change poissonLinkMass x y * r ^ siteDegree y =
      Real.exp ((r - 1) * ∑ i, x.val i) *
        (Real.exp ((1 - r) * ∑ i, x.val i) * r ^ siteDegree y * poissonLinkMass x y)
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
    rw [show (r - 1) * (∑ i, x.val i) + (1 - r) * (∑ i, x.val i) = 0 by ring,
      Real.exp_zero]
    ring
  · simp

/-- The shifted particle total has the scalar Poisson distribution in the interior. -/
theorem degreeMass_eq_poissonMass_of_collisionFree {n : ℕ} (x : CChamber n)
    (hx : CollisionFree x) : degreeMass x = poissonMass (∑ i, x.val i) := by
  apply eq_of_tsum_mul_pow_eq (hasSum_degreeMass_of_collisionFree x hx).summable
    (hasSum_poissonMass _).summable
  intro r hr
  have h := (hasSum_poissonLinkMass_mul_pow_siteDegree_of_collisionFree x hx hr.1).tsum_fiberwise siteDegree
  have hf (k : ℕ) : (∑' y : siteDegree ⁻¹' {k}, poissonLinkMass x y.val * r ^ siteDegree y.val) =
      degreeMass x k * r ^ k := by
    rw [tsum_siteDegree_fiber (fun y => poissonLinkMass x y * r ^ siteDegree y) k]
    unfold degreeMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    rw [mem_degreeSlice y |>.mp hy]
  simp_rw [hf] at h
  rw [h.tsum_eq, (hasSum_poissonMass_mul_pow (∑ i, x.val i) r).tsum_eq]
  congr 1
  ring

/-- The finite shifted-total law extends continuously to every collision face. -/
theorem degreeMass_eq_poissonMass {n : ℕ} (x : CChamber n) :
    degreeMass x = poissonMass (∑ i, x.val i) := by
  funext k
  have hc : Continuous (fun z : CChamber n => poissonMass (∑ i, z.val i) k) := by
    unfold poissonMass
    fun_prop
  have hclosed := isClosed_eq (continuous_degreeMass k) hc
  exact hclosed.mem_of_tendsto (tendsto_positiveStrictApprox x)
    (Filter.Eventually.of_forall fun m => congrFun
      (degreeMass_eq_poissonMass_of_collisionFree (positiveStrictApprox x m)
        (collisionFree_positiveStrictApprox x m)) k)

private theorem finite_siteDegree_fiber (n k : ℕ) :
    (siteDegree ⁻¹' {k} : Set (DChamber n)).Finite := by
  classical
  exact (degreeSlice n k).finite_toSet.subset fun y hy => (mem_degreeSlice y).mpr hy

/-- Boundary-safe normalization: no mass escapes when coordinates collide. -/
theorem hasSum_poissonLinkMass {n : ℕ} (x : CChamber n) :
    HasSum (poissonLinkMass x) 1 := by
  have hgroup : HasSum (degreeMass x) 1 := by
    rw [degreeMass_eq_poissonMass]
    exact hasSum_poissonMass _
  have hs : Summable (poissonLinkMass x) := by
    apply (summable_partition (poissonLinkMass_nonneg x)
      (s := fun k : ℕ => siteDegree ⁻¹' {k}) ?_).mpr
    · refine ⟨?_, ?_⟩
      · intro k
        let := (finite_siteDegree_fiber n k).fintype
        exact (hasSum_fintype _).summable
      · convert hgroup.summable using 1
        funext k
        exact tsum_siteDegree_fiber (poissonLinkMass x) k
    · intro y
      exact ⟨siteDegree y, rfl, fun k hk => hk.symm⟩
  have h := hs.hasSum.tsum_fiberwise siteDegree
  have h' : HasSum (degreeMass x) (∑' y, poissonLinkMass x y) := by
    convert h using 1
    funext k
    exact (tsum_siteDegree_fiber (poissonLinkMass x) k).symm
  exact h'.unique hgroup ▸ hs.hasSum

/-- The polynomial extension of equation (8) is a Markov kernel on the full chamber. -/
instance poissonLink_isMarkovKernel (n : ℕ) : IsMarkovKernel (poissonLink n) where
  isProbabilityMeasure x := ⟨by
    rw [poissonLink_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg (poissonLinkMass_nonneg x)
        (hasSum_poissonLinkMass x).summable, (hasSum_poissonLinkMass x).tsum_eq]
    exact ENNReal.ofReal_one⟩

/-- Each individual mass is bounded by the Poisson probability of its total degree. -/
theorem poissonLinkMass_le_total {n : ℕ} (x : CChamber n) (y : DChamber n) :
    poissonLinkMass x y ≤ poissonMass (∑ i, x.val i) (siteDegree y) := by
  rw [← degreeMass_eq_poissonMass]
  exact Finset.single_le_sum (fun z _ => poissonLinkMass_nonneg x z)
    ((mem_degreeSlice y).mpr rfl)

/-- Trace is a proper exhaustion of the closed nonnegative chamber, including dimension zero. -/
theorem tendsto_trace_cocompact (n : ℕ) :
    Filter.Tendsto (fun x : CChamber n => ∑ i, x.val i)
      (Filter.cocompact (CChamber n)) Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  have hK : IsCompact ((fun x : CChamber n => x.val) ⁻¹'
      Set.Icc (fun _ => (0 : ℝ)) (fun _ => max b 0)) :=
    (isClosed_closedChamber n).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  filter_upwards [hK.compl_mem_cocompact] with x hx
  by_contra hxb
  apply hx
  refine ⟨x.property.2, ?_⟩
  intro i
  have hsingle := Finset.single_le_sum (s := Finset.univ) (f := fun i => x.val i)
    (fun j _ => x.property.2 j) (Finset.mem_univ i)
  exact hsingle.trans ((le_of_not_ge hxb).trans (le_max_left _ _))

theorem tendsto_poissonMass_atTop (k : ℕ) :
    Filter.Tendsto (fun t : ℝ => poissonMass t k) Filter.atTop (nhds 0) := by
  convert (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial : ℝ) using 1
  · funext t
    unfold poissonMass
    ring
  · simp

/-- Every fixed target mass vanishes as the continuous starting configuration escapes. -/
theorem tendsto_poissonLinkMass_cocompact {n : ℕ} (y : DChamber n) :
    Filter.Tendsto (fun x : CChamber n => poissonLinkMass x y)
      (Filter.cocompact (CChamber n)) (nhds 0) :=
  squeeze_zero (fun x => poissonLinkMass_nonneg x y)
    (fun x => poissonLinkMass_le_total x y)
    ((tendsto_poissonMass_atTop (siteDegree y)).comp (tendsto_trace_cocompact n))

/-- The continuous fixed-target columns of the forward link vanish at infinity. -/
def poissonLinkColumn {n : ℕ} (y : DChamber n) : C₀(CChamber n, ℝ) where
  toFun x := poissonLinkMass x y
  continuous_toFun := continuous_poissonLinkMass y
  zero_at_infty' := tendsto_poissonLinkMass_cocompact y

private theorem summable_weighted_mass {n : ℕ} (x : CChamber n)
    (f : DChamber n →ᵇ ℝ) : Summable (fun y => poissonLinkMass x y * f y) := by
  apply ((hasSum_poissonLinkMass x).summable.mul_right ‖f‖).of_norm_bounded
  intro y
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (poissonLinkMass_nonneg x y)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (poissonLinkMass_nonneg x y)

/-- The Markov mass bound controls every finite-support approximation uniformly in the start. -/
private theorem norm_tsum_sub_sum_poissonLinkMass_le {n : ℕ} (f : DChamber n →ᵇ ℝ)
    (S : Finset (DChamber n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ y ∉ S, ‖f y‖ ≤ ε) (x : CChamber n) :
    ‖(∑' y, poissonLinkMass x y * f y) - ∑ y ∈ S, poissonLinkMass x y * f y‖ ≤ ε := by
  have hs := summable_weighted_mass x f
  have hm := (hasSum_poissonLinkMass x).summable
  have htail : Summable (fun y : {y : DChamber n // y ∉ S} => poissonLinkMass x y.val * f y.val) :=
    hs.subtype _
  have htailm : Summable (fun y : {y : DChamber n // y ∉ S} => poissonLinkMass x y.val) :=
    hm.subtype _
  have htail_le : (∑' y : {y : DChamber n // y ∉ S}, poissonLinkMass x y.val) ≤ 1 := by
    have he := hm.sum_add_tsum_subtype_compl S
    rw [(hasSum_poissonLinkMass x).tsum_eq] at he
    have hn : 0 ≤ ∑ y ∈ S, poissonLinkMass x y := Finset.sum_nonneg fun y _ => poissonLinkMass_nonneg x y
    linarith
  have hsplit := hs.sum_add_tsum_subtype_compl S
  rw [show (∑' y, poissonLinkMass x y * f y) - ∑ y ∈ S, poissonLinkMass x y * f y =
      ∑' y : {y : DChamber n // y ∉ S}, poissonLinkMass x y.val * f y.val by linarith]
  calc
    _ ≤ ∑' y : {y : DChamber n // y ∉ S}, ‖poissonLinkMass x y.val * f y.val‖ :=
      norm_tsum_le_tsum_norm htail.norm
    _ ≤ ∑' y : {y : DChamber n // y ∉ S}, poissonLinkMass x y.val * ε := by
      apply htail.norm.tsum_le_tsum _ (htailm.mul_right ε)
      intro y
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (poissonLinkMass_nonneg x y.val)]
      exact mul_le_mul_of_nonneg_left (hf y.val y.property) (poissonLinkMass_nonneg x y.val)
    _ = (∑' y : {y : DChamber n // y ∉ S}, poissonLinkMass x y.val) * ε := tsum_mul_right
    _ ≤ ε := by nlinarith

private theorem c0_finite_approximation {n : ℕ} (f : C₀(DChamber n, ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : Finset (DChamber n), ∀ y ∉ S, ‖f y‖ ≤ ε := by
  classical
  have hsmall := Metric.tendsto_nhds.mp (zero_at_infty f) ε hε
  simp only [Filter.cocompact_eq_cofinite, dist_zero_right] at hsmall
  have hfinite := Filter.eventually_cofinite.mp hsmall
  refine ⟨hfinite.toFinset, ?_⟩
  intro y hy
  have hnot : ¬¬‖f y‖ < ε := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hy
  exact (not_not.mp hnot).le

/-- The action of the Poisson link is the uniform limit of its finite-support actions. -/
theorem tendstoUniformly_sum_poissonLinkMass {n : ℕ} (f : C₀(DChamber n, ℝ)) :
    TendstoUniformly (fun S : Finset (DChamber n) => fun x : CChamber n =>
      ∑ y ∈ S, poissonLinkMass x y * f y)
      (fun x => ∑' y, poissonLinkMass x y * f y) Filter.atTop := by
  classical
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨S, hS⟩ := c0_finite_approximation f (half_pos hε)
  apply Filter.eventually_atTop.mpr
  refine ⟨S, fun T hT x => ?_⟩
  rw [dist_eq_norm]
  apply (norm_tsum_sub_sum_poissonLinkMass_le f.toBCF T (half_pos hε).le
    (fun y hy => hS y (fun hyS => hy (hT hyS))) x).trans_lt
  linarith

/-- Forward integration preserves continuity and vanishing at infinity. -/
def poissonLinkAction {n : ℕ} (f : C₀(DChamber n, ℝ)) : C₀(CChamber n, ℝ) where
  toFun x := ∑' y, poissonLinkMass x y * f y
  continuous_toFun := (tendstoUniformly_sum_poissonLinkMass f).continuous
    (Filter.Frequently.of_forall fun S => continuous_finsetSum _ fun y _ =>
      (continuous_poissonLinkMass y).mul continuous_const)
  zero_at_infty' := by
    classical
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S, hS⟩ := c0_finite_approximation f (half_pos hε)
    have hfin : Filter.Tendsto (fun x : CChamber n => ∑ y ∈ S, poissonLinkMass x y * f y)
        (Filter.cocompact _) (nhds 0) := by
      convert tendsto_finsetSum S (fun y _ => (tendsto_poissonLinkMass_cocompact y).mul_const (f y)) using 1
      simp
    filter_upwards [Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)] with x hx
    rw [dist_zero_right] at hx ⊢
    calc
      _ ≤ ‖(∑' y, poissonLinkMass x y * f y) - ∑ y ∈ S, poissonLinkMass x y * f y‖ +
          ‖∑ y ∈ S, poissonLinkMass x y * f y‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / 2 + ‖∑ y ∈ S, poissonLinkMass x y * f y‖ :=
        add_le_add (norm_tsum_sub_sum_poissonLinkMass_le f.toBCF S (half_pos hε).le hS x) le_rfl
      _ < ε := by linarith

@[simp] theorem poissonLink_real_singleton {n : ℕ} (x : CChamber n) (y : DChamber n) :
    (poissonLink n x).real {y} = poissonLinkMass x y := by
  rw [Measure.real, poissonLink_apply, withDensity_apply _ (measurableSet_singleton y)]
  simp [ENNReal.toReal_ofReal (poissonLinkMass_nonneg x y)]

/-- The explicit C₀ action is integration against the globally normalized kernel. -/
theorem poissonLinkAction_apply {n : ℕ} (f : C₀(DChamber n, ℝ)) (x : CChamber n) :
    poissonLinkAction f x = ∫ y, f y ∂(poissonLink n x) := by
  have hint : Integrable (fun y => f y) (poissonLink n x) := by
    apply (integrable_const ‖f.toBCF‖).mono' f.continuous.aestronglyMeasurable
    exact ae_of_all _ fun y => f.toBCF.norm_coe_le_norm y
  rw [integral_countable hint]
  simp only [poissonLink_real_singleton, smul_eq_mul]
  rfl

/-- The forward Poisson link is Feller–Markov, also at every collision boundary. -/
theorem poissonLink_isFellerMarkov (n : ℕ) : IsFellerMarkov (poissonLink n) := by
  refine ⟨inferInstance, fun f => ⟨poissonLinkAction f, fun x => poissonLinkAction_apply f x⟩⟩

/-- Positive spatial dilations are homeomorphisms of the closed chamber. -/
def dilateHomeomorph {n : ℕ} (σ : ℝ≥0) (hσ : 0 < σ) : CChamber n ≃ₜ CChamber n where
  toFun := dilate σ
  invFun := dilate σ⁻¹
  left_inv x := by
    apply Subtype.ext
    funext i
    change ((σ : ℝ)⁻¹ * ((σ : ℝ) * x.val i)) = x.val i
    rw [← mul_assoc, inv_mul_cancel₀ (show (σ : ℝ) ≠ 0 by exact_mod_cast hσ.ne'), one_mul]
  right_inv x := by
    apply Subtype.ext
    funext i
    change ((σ : ℝ) * ((σ : ℝ)⁻¹ * x.val i)) = x.val i
    rw [← mul_assoc, mul_inv_cancel₀ (show (σ : ℝ) ≠ 0 by exact_mod_cast hσ.ne'), one_mul]
  continuous_toFun := continuous_dilate σ
  continuous_invFun := continuous_dilate σ⁻¹

@[simp] theorem poissonLinkScaled_apply {n : ℕ} (σ : ℝ≥0) (x : CChamber n) :
    poissonLinkScaled n σ x = poissonLink n (dilate σ x) := by
  rw [poissonLinkScaled, dilationKernel, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]

instance poissonLinkScaled_isMarkovKernel (n : ℕ) (σ : ℝ≥0) :
    IsMarkovKernel (poissonLinkScaled n σ) := by
  unfold poissonLinkScaled dilationKernel
  infer_instance

/-- Positive-scale Poisson links preserve C₀ and remain Markov at collisions. -/
theorem poissonLinkScaled_isFellerMarkov (n : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) :
    IsFellerMarkov (poissonLinkScaled n σ) := by
  refine ⟨inferInstance, ?_⟩
  intro f
  refine ⟨(poissonLinkAction f).comp (dilateHomeomorph σ hσ).toCocompactMap, ?_⟩
  intro x
  rw [poissonLinkScaled_apply]
  exact poissonLinkAction_apply f (dilate σ x)

/-- Every nonnegative scalar test of the shifted particle total follows the scalar Poisson law. -/
theorem hasSum_poissonLinkMass_mul_siteDegree {n : ℕ} (x : CChamber n)
    (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {a : ℝ}
    (hscalar : HasSum (fun k => poissonMass (∑ i, x.val i) k * g k) a) :
    HasSum (fun y => poissonLinkMass x y * g (siteDegree y)) a := by
  have hfiber (k : ℕ) :
      (∑' y : siteDegree ⁻¹' {k}, poissonLinkMass x y.val * g (siteDegree y.val)) =
        poissonMass (∑ i, x.val i) k * g k := by
    rw [tsum_siteDegree_fiber (fun y => poissonLinkMass x y * g (siteDegree y)) k]
    have hd := congrFun (degreeMass_eq_poissonMass x) k
    rw [← hd, degreeMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    rw [(mem_degreeSlice y).mp hy]
  have hs : Summable (fun y => poissonLinkMass x y * g (siteDegree y)) := by
    apply (summable_partition (fun y => mul_nonneg (poissonLinkMass_nonneg x y) (hg _))
      (s := fun k : ℕ => siteDegree ⁻¹' {k}) ?_).mpr
    · refine ⟨?_, ?_⟩
      · intro k
        let := (finite_siteDegree_fiber n k).fintype
        exact (hasSum_fintype _).summable
      · simpa only [hfiber] using hscalar.summable
    · intro y
      exact ⟨siteDegree y, rfl, fun k hk => hk.symm⟩
  have h := hs.hasSum.tsum_fiberwise siteDegree
  simp_rw [hfiber] at h
  exact h.unique hscalar ▸ hs.hasSum

/-- Boundary-safe generating function of the shifted particle total. -/
theorem hasSum_poissonLinkMass_mul_pow_siteDegree {n : ℕ} (x : CChamber n)
    {z : ℝ} (hz : 0 ≤ z) :
    HasSum (fun y => poissonLinkMass x y * z ^ siteDegree y)
      (Real.exp ((∑ i, x.val i) * (z - 1))) :=
  hasSum_poissonLinkMass_mul_siteDegree x (fun k => z ^ k) (fun k => pow_nonneg hz k)
    (hasSum_poissonMass_mul_pow (∑ i, x.val i) z)

/-- Factorial moments of the shifted total, including boundary configurations. -/
theorem hasSum_poissonLinkMass_mul_descFactorial_siteDegree {n : ℕ} (x : CChamber n) (k : ℕ) :
    HasSum (fun y => poissonLinkMass x y * ((siteDegree y).descFactorial k : ℝ))
      ((∑ i, x.val i) ^ k) :=
  hasSum_poissonLinkMass_mul_siteDegree x (fun m => (m.descFactorial k : ℝ))
    (fun _m => Nat.cast_nonneg _) (hasSum_poissonMass_descFactorial _ k)

/-- Integrability and expectation of any nonnegative test of the shifted total. -/
theorem integral_poissonLink_siteDegree {n : ℕ} (x : CChamber n)
    (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {a : ℝ}
    (hscalar : HasSum (fun k => poissonMass (∑ i, x.val i) k * g k) a) :
    Integrable (fun y => g (siteDegree y)) (poissonLink n x) ∧
      (∫ y, g (siteDegree y) ∂(poissonLink n x)) = a := by
  have hs := hasSum_poissonLinkMass_mul_siteDegree x g hg hscalar
  have hint : Integrable (fun y => g (siteDegree y)) (poissonLink n x) := by
    rw [← Measure.sum_smul_dirac (poissonLink n x)]
    apply integrable_sum_dirac (fun y => measure_ne_top _ _)
    simpa only [← measureReal_def, poissonLink_real_singleton, Real.norm_eq_abs,
      abs_of_nonneg (hg _)] using hs.summable
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]
  simpa only [poissonLink_real_singleton, smul_eq_mul] using hs.tsum_eq

/-- The trace Laplace transform of the forward link, with its exact degree shift. -/
theorem integral_poissonLink_trace_laplace {n : ℕ} (x : CChamber n) (s : ℝ) :
    (∫ y, Real.exp (-(s * (∑ i, (y.val i : ℝ)))) ∂(poissonLink n x)) =
      Real.exp (-(s * (degree n : ℝ))) *
        Real.exp ((∑ i, x.val i) * (Real.exp (-s) - 1)) := by
  have h := integral_poissonLink_siteDegree x (fun k => Real.exp (-s) ^ k)
    (fun k => (pow_pos (Real.exp_pos _) k).le) (hasSum_poissonMass_mul_pow _ _)
  have hfun (y : DChamber n) : Real.exp (-(s * (∑ i, (y.val i : ℝ)))) =
      Real.exp (-(s * (degree n : ℝ))) * Real.exp (-s) ^ siteDegree y := by
    rw [← Real.exp_nat_mul]
    rw [← Real.exp_add]
    congr 1
    have hy := congrArg (fun k : ℕ => (k : ℝ)) (siteDegree_add_degree y)
    push_cast at hy
    rw [← hy]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, h.2]

end
end LeanGateway
