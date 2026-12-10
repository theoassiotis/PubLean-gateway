module

public import LeanGateway.DiscreteDeterminant
public import LeanGateway.SemigroupRelations
public import LeanGateway.GammaFeller

@[expose] public section

namespace LeanGateway

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology ZeroAtInfty
noncomputable section
set_option backward.isDefEq.respectTransparency false

@[simp] theorem nonstationaryD_zero (n : ℕ) (β : ℝ) :
    nonstationaryD n β 0 = Kernel.id := by simp [nonstationaryD]

 theorem nonstationaryD_comp {n : ℕ} {β : ℝ} (hβ : 0 < β) (s t : ℝ≥0) :
    nonstationaryD n β (s + t) = nonstationaryD n β t ∘ₖ nonstationaryD n β s := by
  by_cases hs : s = 0
  · subst s; simp
  by_cases ht : t = 0
  · subst t; simp
  have hst : s + t ≠ 0 := by positivity
  simp only [nonstationaryD, ite_eq_right hs, ite_eq_right ht, ite_eq_right hst]
  rw [discreteAffine_comp hβ 1 s 1 t (by simp) (by simp)]
  simp [add_comm]

theorem nonstationaryD_isMarkovKernel {n : ℕ} {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    IsMarkovKernel (nonstationaryD n β t) := by
  by_cases ht : t = 0
  · subst t; simp only [nonstationaryD_zero]; infer_instance
  · simp only [nonstationaryD, ite_eq_right ht]
    exact discreteAffine_isMarkovKernel hβ 1 t (by norm_num) (by simp)

@[simp] theorem decay_add (s t : ℝ≥0) : decay (s + t) = decay t * decay s := by
  apply NNReal.eq
  change Real.exp (-((s : ℝ) + (t : ℝ))) = Real.exp (-(t : ℝ)) * Real.exp (-(s : ℝ))
  rw [show -((s : ℝ) + (t : ℝ)) = -(t : ℝ) + -(s : ℝ) by ring, Real.exp_add]

@[simp] theorem stationaryD_zero (n : ℕ) (β : ℝ) (σ : ℝ≥0) :
    stationaryD n β σ 0 = Kernel.id := by simp [stationaryD]

theorem stationaryD_comp {n : ℕ} {β : ℝ} (hβ : 0 < β) (σ s t : ℝ≥0) :
    stationaryD n β σ (s + t) = stationaryD n β σ t ∘ₖ stationaryD n β σ s := by
  by_cases hs : s = 0
  · subst s; simp
  by_cases ht : t = 0
  · subst t; simp
  have hst : s + t ≠ 0 := by positivity
  have hbound (r : ℝ≥0) : (decay r : ℝ) ≤ 1 + (σ * (1 - decay r) : ℝ≥0) := by
    have h := decay_le_one r
    have hd : (0 : ℝ) ≤ (σ * (1 - decay r) : ℝ≥0) := NNReal.coe_nonneg _
    exact (show (decay r : ℝ) ≤ 1 from h).trans (by linarith)
  simp only [stationaryD, ite_eq_right hs, ite_eq_right ht, ite_eq_right hst]
  rw [discreteAffine_comp hβ _ _ _ _ (hbound s) (hbound t), decay_add]
  congr 1
  apply NNReal.eq
  have hp : decay t * decay s ≤ 1 := by rw [← decay_add]; exact decay_le_one _
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub (decay_le_one t),
    NNReal.coe_sub (decay_le_one s), NNReal.coe_sub hp, NNReal.coe_one]
  ring

theorem stationaryD_isMarkovKernel {n : ℕ} {β : ℝ} (hβ : 0 < β) (σ t : ℝ≥0) :
    IsMarkovKernel (stationaryD n β σ t) := by
  by_cases ht : t = 0
  · subst t; simp only [stationaryD_zero]; infer_instance
  · simp only [stationaryD, ite_eq_right ht]
    apply discreteAffine_isMarkovKernel hβ _ _ (decay_pos t)
    have h := decay_le_one t
    have hd : (0 : ℝ) ≤ (σ * (1 - decay t) : ℝ≥0) := NNReal.coe_nonneg _
    exact (show (decay t : ℝ) ≤ 1 from h).trans (by linarith)

/-- The discrete Vandermonde is a product of positive integers. -/
theorem one_le_discrete_vandermonde {n : ℕ} (x : DChamber n) :
    1 ≤ vandermonde (dReal x) := by
  rw [vandermonde, Matrix.det_vandermonde]
  apply Finset.one_le_prod₀
  intro i hi
  apply Finset.one_le_prod₀
  intro j hj
  have h := Nat.add_one_le_iff.mpr (x.property (Finset.mem_Ioi.mp hj))
  have hc : (x.val i : ℝ) + 1 ≤ (x.val j : ℝ) := by exact_mod_cast h
  change 1 ≤ (x.val j : ℝ) - (x.val i : ℝ)
  linarith

/-- A columnwise exponential bound on scalar rows bounds their ordered determinant. -/
theorem norm_orderedDiscreteMinor_le {n : ℕ} (p : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (ρ : ℝ)
    (hbound : ∀ a b, ‖p a b‖ ≤ c b * ρ ^ a) (x y : DChamber n) :
    ‖orderedDiscreteMinor p x y‖ ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∏ j, c (y.val j)) * ρ ^ (∑ i, x.val i) := by
  classical
  rw [orderedDiscreteMinor, Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖(Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin n, p (x.val (σ i)) (y.val i)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (∏ j, c (y.val j)) * ρ ^ (∑ i, x.val i) := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
        rw [Real.norm_eq_abs, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]
      rw [norm_mul, hs, one_mul, norm_prod]
      calc
        _ ≤ ∏ i : Fin n, c (y.val i) * ρ ^ x.val (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hbound _ _)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp σ]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Each fixed target minor decays exponentially in the sum of the starting sites. -/
theorem discreteAffineDensity_exponential_bound {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : 0 < u) (hbound : (u : ℝ) ≤ 1 + (d : ℝ)) (y : DChamber n) :
    ∃ c ρ : ℝ, 0 ≤ c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : DChamber n, discreteAffineDensity β u d x y ≤ c * ρ ^ (∑ i, x.val i) := by
  let A : ℝ := 1 + (d : ℝ) * (1 - 1 / 2)
  let ρ : ℝ := 1 - (u : ℝ) * (1 - 1 / 2) / A
  let c : ℕ → ℝ := fun b => A ^ (-β) / (1 / 2 : ℝ) ^ b
  have hA : 0 < A := by dsimp [A]; positivity
  have hρ0 : 0 ≤ ρ := by
    apply sub_nonneg.mpr
    apply (div_le_one hA).mpr
    dsimp [A]
    nlinarith
  have hρ1 : ρ < 1 := by
    have hdiv : 0 < (u : ℝ) * (1 - 1 / 2) / A :=
      div_pos (mul_pos (show (0 : ℝ) < u from hu) (by norm_num)) hA
    dsimp [ρ]
    linarith
  have hc (b : ℕ) : 0 ≤ c b := by dsimp [c]; positivity
  have hrow (a b : ℕ) : ‖affineDiscreteMass β u d a b‖ ≤ c b * ρ ^ a := by
    rw [Real.norm_eq_abs, abs_of_nonneg (affineDiscreteMass_nonneg hβ u d hbound _ _)]
    have hb := affineDiscreteMass_mul_pow_le hβ u d hbound a b
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    change affineDiscreteMass β u d a b * (1 / 2 : ℝ) ^ b ≤ A ^ (-β) * ρ ^ a at hb
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ b)).mpr hb
  let M : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∏ j, c (y.val j)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdet (x : DChamber n) :
      orderedDiscreteMinor (affineDiscreteMass β u d) x y ≤ M * ρ ^ (∑ i, x.val i) := by
    have hn := norm_orderedDiscreteMinor_le (affineDiscreteMass β u d) c ρ hrow x y
    have hp : 0 ≤ orderedDiscreteMinor (affineDiscreteMass β u d) x y :=
      affineDiscreteMass_totallyNonneg hβ u d hbound x.property y.property
    rwa [Real.norm_eq_abs, abs_of_nonneg hp] at hn
  have hvy := discrete_vandermonde_pos y
  refine ⟨((u : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y) * M, ρ, by positivity,
    hρ0, hρ1, ?_⟩
  intro x
  let a : ℝ := ((u : ℝ) ^ degree n)⁻¹ * vandermonde (dReal y)
  have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (pow_nonneg u.coe_nonneg _))
    (discrete_vandermonde_pos y).le
  change a / vandermonde (dReal x) * orderedDiscreteMinor (affineDiscreteMass β u d) x y ≤
    a * M * ρ ^ (∑ i, x.val i)
  calc
    _ ≤ a * orderedDiscreteMinor (affineDiscreteMass β u d) x y :=
      mul_le_mul_of_nonneg_right (div_le_self ha (one_le_discrete_vandermonde x))
        (affineDiscreteMass_totallyNonneg hβ u d hbound x.property y.property)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (hdet x) ha
      simpa only [mul_assoc] using hh

/-- The exact affine kernel escapes every fixed singleton at spatial infinity. -/
theorem discreteAffine_singleton_escape {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : 0 < u) (hbound : (u : ℝ) ≤ 1 + (d : ℝ)) (y : DChamber n) :
    Tendsto (fun x => (discreteAffine n β u d x).real {y}) (cocompact _) (𝓝 0) := by
  obtain ⟨c, ρ, hc, hρ0, hρ1, hb⟩ := discreteAffineDensity_exponential_bound hβ u d hu hbound y
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
    (tendsto_discrete_total_cocompact n)).const_mul c
  simp only [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro x; exact ENNReal.toReal_nonneg
  · intro x
    change (discreteAffine n β u d x).real {y} ≤ c * ρ ^ (∑ i, x.val i)
    rw [measureReal_def, discreteAffine_singleton,
      ENNReal.toReal_ofReal (discreteAffineDensity_nonneg hβ u d hbound x y)]
    exact hb x

/-- Compact target sets are finite, so singleton escape gives compact escape. -/
theorem discreteAffine_compact_escape {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : 0 < u) (hbound : (u : ℝ) ≤ 1 + (d : ℝ))
    {C : Set (DChamber n)} (hC : IsCompact C) :
    Tendsto (fun x => (discreteAffine n β u d x).real C) (cocompact _) (𝓝 0) := by
  let := discreteAffine_isMarkovKernel (n := n) hβ u d hu hbound
  let s := hC.finite_of_discrete.toFinset
  have hs : (s : Set (DChamber n)) = C := hC.finite_of_discrete.coe_toFinset
  have he (x : DChamber n) : (discreteAffine n β u d x).real C =
      ∑ y ∈ s, (discreteAffine n β u d x).real {y} := by
    rw [measureReal_def, ← hs, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]
    rfl
  simp_rw [he]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum s (fun y hy => discreteAffine_singleton_escape hβ u d hu hbound y)

/-- The exact determinant transition maps functions vanishing at infinity into themselves. -/
theorem discreteAffine_isFellerMarkov {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u d : ℝ≥0) (hu : 0 < u) (hbound : (u : ℝ) ≤ 1 + (d : ℝ)) :
    IsFellerMarkov (discreteAffine n β u d) := by
  let := discreteAffine_isMarkovKernel (n := n) hβ u d hu hbound
  exact isFellerMarkov_of_compact_escape _
    (fun C hC => discreteAffine_compact_escape hβ u d hu hbound hC)

@[simp] theorem discreteAffineDensity_identity_self {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x : DChamber n) : discreteAffineDensity β 1 0 x x = 1 := by
  classical
  have hmat : (Matrix.of fun i j : Fin n => affineDiscreteMass β 1 0 (x.val i) (x.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, affineDiscreteMass_identity hβ, Matrix.one_apply]
    simp [x.property.injective.eq_iff, eq_comm]
  unfold discreteAffineDensity
  rw [hmat, Matrix.det_one]
  simp [discrete_vandermonde_ne_zero]

/-- Joint parameter continuity at the identity survives the determinant normalization. -/
theorem continuousAt_discreteAffineDensity_identity {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : DChamber n) :
    ContinuousAt (fun p : ℝ≥0 × ℝ≥0 => discreteAffineDensity β p.1 p.2 x y) (1, 0) := by
  have hm : Continuous (fun p : ℝ≥0 × ℝ≥0 =>
      (Matrix.of fun i j : Fin n => affineDiscreteMass β p.1 p.2 (x.val i) (y.val j)).det) :=
    Continuous.matrix_det (continuous_matrix fun i j => continuous_affineDiscreteMass hβ.le _ _)
  unfold discreteAffineDensity
  apply ContinuousAt.mul
  · exact ((((NNReal.continuous_coe.comp continuous_fst).pow (degree n)).continuousAt.inv₀
      (by simp)).mul_const _).div_const _
  · exact hm.continuousAt

end
end LeanGateway
