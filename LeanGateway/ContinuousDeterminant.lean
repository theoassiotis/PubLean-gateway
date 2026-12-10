module

public import LeanGateway.ChamberDilation
public import LeanGateway.GammaLink
public import LeanGateway.ScalarContinuous
public import DetStructures.Intertwining.CauchyBinet

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace LeanGateway

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

/-- A fixed positive lower bound for Gamma on every natural shift of a positive shape. -/
theorem gamma_nat_shift_lower_bound {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    min (Real.Gamma β) (Real.Gamma (β + 1)) ≤ Real.Gamma (β + (k : ℝ)) := by
  have hs (j : ℕ) : Real.Gamma (β + 1) ≤ Real.Gamma (β + ((j + 1 : ℕ) : ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hshape : β + ((j + 1 + 1 : ℕ) : ℝ) = (β + ((j + 1 : ℕ) : ℝ)) + 1 := by
        push_cast
        ring
      rw [hshape, Real.Gamma_add_one (s := β + ((j + 1 : ℕ) : ℝ)) (by positivity)]
      apply ih.trans
      have hg := Real.Gamma_pos_of_pos (show 0 < β + ((j + 1 : ℕ) : ℝ) by positivity)
      have hcoef : 1 ≤ β + ((j + 1 : ℕ) : ℝ) := by
        have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        push_cast
        linarith
      nlinarith
  cases k with
  | zero => simp
  | succ k => exact (min_le_right _ _).trans (hs k)

/-- Pointwise absolute convergence of the one-coordinate Poisson–Gamma contraction. -/
theorem summable_poissonMass_mul_gammaDensity {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    (y : ℝ) : Summable (fun k : ℕ => poissonMass r k * gammaDensity ((k : ℝ) + β) y) := by
  by_cases hy : 0 < y
  · let C : ℝ := min (Real.Gamma β) (Real.Gamma (β + 1))
    have hC : 0 < C := lt_min (Real.Gamma_pos_of_pos hβ) (Real.Gamma_pos_of_pos (by positivity))
    let B : ℝ := y ^ (β - 1) * Real.exp (-y) / C
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hs : Summable (fun k : ℕ => B * (poissonMass r k * y ^ k)) :=
      (hasSum_poissonMass_mul_pow r y).summable.mul_left B
    apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (poissonMass_nonneg hr k) (gammaDensity_nonneg (by positivity) y)) _ hs
    intro k
    have hgamma : gammaDensity ((k : ℝ) + β) y ≤ B * y ^ k := by
      unfold gammaDensity
      rw [ite_eq_left hy, show (k : ℝ) + β - 1 = (k : ℝ) + (β - 1) by ring,
        Real.rpow_add hy, Real.rpow_natCast]
      have hg : 0 < Real.Gamma ((k : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
      have hcg : C ≤ Real.Gamma ((k : ℝ) + β) := by
        simpa [C, add_comm] using gamma_nat_shift_lower_bound hβ k
      calc
        y ^ k * y ^ (β - 1) * Real.exp (-y) / Real.Gamma ((k : ℝ) + β)
            ≤ y ^ k * y ^ (β - 1) * Real.exp (-y) / C :=
          div_le_div_of_nonneg_left (by positivity) hC hcg
        _ = B * y ^ k := by dsimp [B]; ring
    calc
      poissonMass r k * gammaDensity ((k : ℝ) + β) y ≤ poissonMass r k * (B * y ^ k) :=
        mul_le_mul_of_nonneg_left hgamma (poissonMass_nonneg hr k)
      _ = B * (poissonMass r k * y ^ k) := by ring
  · simp [gammaDensity, hy]

/-- The Gamma evaluation alternant has nonnegative determinant on the closed chamber. -/
theorem det_gammaDensity_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (z : DChamber n) (y : CChamber n) :
    0 ≤ (Matrix.of fun i j : Fin n => gammaDensity ((z.val i : ℝ) + β) (y.val j)).det := by
  by_cases hy : CollisionFree y
  · have hvy : 0 < vandermonde y.val := vandermonde_pos_of_strictMono hy
    have hvz : 0 < vandermonde (dReal z) := vandermonde_pos_of_strictMono (dReal_strictMono z)
    have h := gammaLinkDensity_nonneg hβ z y
    unfold gammaLinkDensity at h
    exact (mul_nonneg_iff_of_pos_left (div_pos hvy hvz)).mp h
  · have hn : ¬Function.Injective y.val := fun hi => hy (y.property.1.strictMono_of_injective hi)
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hn
    rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [heq])]

/-- Nonnegativity of the Poisson evaluation alternant on the nonnegative chamber. -/
theorem det_poissonMass_nonneg {n : ℕ} (x : CChamber n) (z : DChamber n) :
    0 ≤ (Matrix.of fun i j : Fin n => poissonMass (x.val i) (z.val j)).det := by
  have hv : 0 ≤ vandermonde x.val := by
    rw [vandermonde, Matrix.det_vandermonde]
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr (x.property.1 (Finset.mem_Ioi.mp hj).le)
  have hs := schurAt_nonneg z x.property.1 x.property.2
  rw [det_poissonMass]
  exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)) (mul_nonneg hs hv)

/-- Countable Cauchy–Binet for the exact Poisson and Gamma link densities. -/
theorem hasSum_poissonLinkMass_mul_gammaLinkDensity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : CChamber n) (hx : CollisionFree x) :
    HasSum (fun z : DChamber n => poissonLinkMass x z * gammaLinkDensity β z y)
      (vandermonde y.val / vandermonde x.val *
        (Matrix.of fun i j : Fin n => ∑' k : ℕ,
          poissonMass (x.val i) k * gammaDensity ((k : ℝ) + β) (y.val j)).det) := by
  let A : Matrix (Fin n) ℕ ℝ := fun i k => poissonMass (x.val i) k
  let B : Matrix ℕ (Fin n) ℝ := fun k j => gammaDensity ((k : ℝ) + β) (y.val j)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑' k, A i k * B k j
  have hentry (i j : Fin n) : HasSum (fun k => A i k * B k j) (C i j) :=
    (summable_poissonMass_mul_gammaDensity hβ (x.property.2 i) (y.val j)).hasSum
  have hn (z : DetStructures.KM.CountableCauchyBinet.Ordered n) :
      0 ≤ (Matrix.of fun i j => A i (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) j).det :=
    mul_nonneg (det_poissonMass_nonneg x z) (det_gammaDensity_nonneg hβ z y)
  have h := (DetStructures.KM.CountableCauchyBinet.determinant_comp A B C hentry hn).mul_left
    (vandermonde y.val / vandermonde x.val)
  convert h using 1
  funext z
  rw [poissonLink_determinant n x z hx, gammaLinkDensity]
  dsimp only [A, B, Matrix.of_apply]
  have hz := discrete_vandermonde_ne_zero z
  field_simp [hz]

/-- The density of the nondilated Poisson–Gamma link composition. -/
noncomputable def poissonGammaDensity {n : ℕ} (β : ℝ) (x y : CChamber n) : ℝ :=
  ∑' z : DChamber n, poissonLinkMass x z * gammaLinkDensity β z y

theorem measurable_poissonGammaDensity {n : ℕ} (β : ℝ) (x : CChamber n) :
    Measurable (poissonGammaDensity β x) :=
  Measurable.tsum fun z => (measurable_gammaLinkDensity β z).const_mul _

theorem poissonGammaDensity_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β) (x y : CChamber n) :
    0 ≤ poissonGammaDensity β x y :=
  tsum_nonneg fun z => mul_nonneg (poissonLinkMass_nonneg x z) (gammaLinkDensity_nonneg hβ z y)

theorem poissonGammaDensity_eq_det {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : CChamber n) (hx : CollisionFree x) :
    poissonGammaDensity β x y = vandermonde y.val / vandermonde x.val *
      (Matrix.of fun i j : Fin n => ∑' k : ℕ,
        poissonMass (x.val i) k * gammaDensity ((k : ℝ) + β) (y.val j)).det :=
  (hasSum_poissonLinkMass_mul_gammaLinkDensity hβ x y hx).tsum_eq

/-- The nondilated kernel composition has its exact countable-mixture density. -/
theorem gammaLink_comp_poissonLink_density {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x : CChamber n) (hx : CollisionFree x) :
    (gammaLink n β ∘ₖ poissonLink n) x = (chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (poissonGammaDensity β x y)) := by
  have hseries (y : CChamber n) :
      ENNReal.ofReal (poissonGammaDensity β x y) =
        ∑' z : DChamber n, ENNReal.ofReal (poissonLinkMass x z) *
          ENNReal.ofReal (gammaLinkDensity β z y) := by
    rw [poissonGammaDensity, ENNReal.ofReal_tsum_of_nonneg
      (fun z => mul_nonneg (poissonLinkMass_nonneg x z) (gammaLinkDensity_nonneg hβ z y))
      (hasSum_poissonLinkMass_mul_gammaLinkDensity hβ x y hx).summable]
    exact tsum_congr fun z => ENNReal.ofReal_mul (poissonLinkMass_nonneg x z)
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, poissonLink_apply,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      ((gammaLink n β).measurable_coe hs), lintegral_count, withDensity_apply _ hs]
  change (∑' z : DChamber n, ENNReal.ofReal (poissonLinkMass x z) * (gammaLink n β z) s) = _
  simp_rw [hseries]
  rw [lintegral_tsum (fun z => ((measurable_gammaLinkDensity β z).ennreal_ofReal.const_mul _).aemeasurable)]
  apply tsum_congr
  intro z
  change ENNReal.ofReal (poissonLinkMass x z) *
    ((chamberVolume n).withDensity (fun y => ENNReal.ofReal (gammaLinkDensity β z y))) s = _
  rw [withDensity_apply _ hs, lintegral_const_mul _ (measurable_gammaLinkDensity β z).ennreal_ofReal]

/-- The spatial Jacobian, determinant row scaling, and both Vandermonde
scalings combine into the paper's `u⁻ᶜ` prefactor. -/
theorem poissonGammaDensity_dilation_eq_continuousDetDensity {n : ℕ} {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (x y : CChamber n) (hx : CollisionFree x) :
    ((v : ℝ) ^ n)⁻¹ * poissonGammaDensity β (dilate (u / v) x) (dilate v⁻¹ y) =
      continuousDetDensity β u v x y := by
  have hu0 : (u : ℝ) ≠ 0 := (show 0 < (u : ℝ) from hu).ne'
  have hv0 : (v : ℝ) ≠ 0 := (show 0 < (v : ℝ) from hv).ne'
  have hσ : 0 < ((u / v : ℝ≥0) : ℝ) := by exact_mod_cast div_pos hu hv
  have hxσ : CollisionFree (dilate (u / v) x) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (hx hij) hσ
  rw [poissonGammaDensity_eq_det hβ _ _ hxσ]
  have hm : (Matrix.of fun i j : Fin n => ∑' k : ℕ,
      poissonMass ((dilate (u / v) x).val i) k *
        gammaDensity ((k : ℝ) + β) ((dilate v⁻¹ y).val j)) =
      Matrix.of (fun i j => (v : ℝ) * affineGammaDensity β u v (x.val i) (y.val j)) := by
    ext i j
    simp only [Matrix.of_apply, affineGammaDensity]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    change poissonMass ((((u / v : ℝ≥0) : ℝ)) * x.val i) k *
        gammaDensity ((k : ℝ) + β) ((((v⁻¹ : ℝ≥0) : ℝ)) * y.val j) =
      (v : ℝ) * (poissonMass ((((u / v : ℝ≥0) : ℝ)) * x.val i) k *
        gammaDensity ((k : ℝ) + β) (y.val j / (v : ℝ)) / (v : ℝ))
    simp only [NNReal.coe_inv, div_eq_mul_inv]
    rw [mul_comm ((v : ℝ)⁻¹) (y.val j)]
    field_simp
  rw [hm, Matrix.det_mul_column]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hVy : vandermonde (dilate v⁻¹ y).val = ((v : ℝ)⁻¹) ^ degree n * vandermonde y.val :=
    vandermonde_mul _ _
  have hVx : vandermonde (dilate (u / v) x).val =
      ((u : ℝ) / (v : ℝ)) ^ degree n * vandermonde x.val :=
    vandermonde_mul _ _
  rw [hVy, hVx]
  unfold continuousDetDensity
  rw [div_pow, inv_pow]
  have hx0 := vandermonde_ne_zero hx
  field_simp
  rfl

/-- The defining kernel composition is the dilation of the nondilated link composition. -/
theorem continuousAffine_apply_eq_map {n : ℕ} (β : ℝ) (u v : ℝ≥0) (x : CChamber n) :
    continuousAffine n β u v x =
      Measure.map (dilate v) ((gammaLink n β ∘ₖ poissonLink n) (dilate (u / v) x)) := by
  rw [continuousAffine, poissonLinkScaled, Kernel.comp_assoc]
  rw [← Kernel.comp_assoc (gammaLink n β) (poissonLink n) (dilationKernel n (u / v))]
  simp only [dilationKernel, Kernel.comp_deterministic_eq_comap,
    Kernel.deterministic_comp_eq_map]
  rw [Kernel.map_apply _ (continuous_dilate v).measurable x, Kernel.comap_apply]

/-- The boundary-safe Poisson–Gamma construction agrees with the continuous
Karlin–McGregor density at every collision-free initial configuration. -/
theorem continuousAffine_hasContinuousDetDensity {n : ℕ} {β : ℝ}
    (hβ : 0 < β) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) :
    HasContinuousDetDensity (continuousAffine n β u v) β u v := by
  intro x hx
  have hσ : 0 < ((u / v : ℝ≥0) : ℝ) := by exact_mod_cast div_pos hu hv
  have hxσ : CollisionFree (dilate (u / v) x) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (hx hij) hσ
  rw [continuousAffine_apply_eq_map,
    gammaLink_comp_poissonLink_density hβ _ hxσ,
    map_dilate_withDensity_ofReal v hv _ (measurable_poissonGammaDensity β _)]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun y => congrArg ENNReal.ofReal
    (poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx)

/-- The identified density is nonnegative before applying `ENNReal.ofReal`. -/
theorem continuousDetDensity_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) (x y : CChamber n) (hx : CollisionFree x) :
    0 ≤ continuousDetDensity β u v x y := by
  rw [← poissonGammaDensity_dilation_eq_continuousDetDensity hβ hu hv x y hx]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property _))
    (poissonGammaDensity_nonneg hβ _ _)

end LeanGateway
