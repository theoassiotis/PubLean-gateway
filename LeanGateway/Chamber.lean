module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace LeanGateway

open MeasureTheory
open scoped NNReal

/-- The weak-order chamber as a subset of real coordinate space. -/
def closedChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ (0 : Fin n → ℝ) ≤ x}

/-- The closed continuous chamber, including repeated and zero coordinates. -/
abbrev CChamber (n : ℕ) := ↥(closedChamber n)

/-- The discrete chamber with its increasing-coordinate convention. -/
abbrev DChamber (n : ℕ) := {x : Fin n → ℕ // StrictMono x}

/-- Partitions of length at most `n`, padded with trailing zeroes. -/
abbrev PaddedPartition (n : ℕ) := {p : Fin n → ℕ // Antitone p}

theorem isClosed_closedChamber (n : ℕ) : IsClosed (closedChamber n) :=
  isClosed_monotone.inter isClosed_Ici

noncomputable def chamberVolume (n : ℕ) : Measure (CChamber n) :=
  (volume : Measure (Fin n → ℝ)).comap (fun x : CChamber n => x.val)

theorem chamberVolume_map (n : ℕ) :
    (chamberVolume n).map (fun x : CChamber n => x.val) =
      (volume : Measure (Fin n → ℝ)).restrict (closedChamber n) :=
  map_comap_subtype_coe (isClosed_closedChamber n).measurableSet volume

def dReal {n : ℕ} (x : DChamber n) : Fin n → ℝ := fun i => x.val i

/-- The paper's collision-free chamber includes configurations with first coordinate zero. -/
def CollisionFree {n : ℕ} (x : CChamber n) : Prop := StrictMono x.val

noncomputable def vandermonde {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.vandermonde x).det

theorem vandermonde_ne_zero {n : ℕ} {x : Fin n → ℝ} (h : StrictMono x) :
    vandermonde x ≠ 0 :=
  (Matrix.det_vandermonde_ne_zero_iff (v := x)).2 h.injective

theorem dReal_strictMono {n : ℕ} (x : DChamber n) : StrictMono (dReal x) := by
  intro i j hij
  exact Nat.cast_lt.mpr (x.property hij)

theorem discrete_vandermonde_ne_zero {n : ℕ} (x : DChamber n) :
    vandermonde (dReal x) ≠ 0 :=
  vandermonde_ne_zero (dReal_strictMono x)

/-- Dilation by a nonnegative scalar preserves the closed chamber. -/
def dilate {n : ℕ} (v : ℝ≥0) (x : CChamber n) : CChamber n :=
  ⟨fun i => (v : ℝ) * x.val i,
    ⟨fun _ _ hij => mul_le_mul_of_nonneg_left (x.property.1 hij) v.property,
      fun i => mul_nonneg v.property (x.property.2 i)⟩⟩

theorem continuous_dilate {n : ℕ} (v : ℝ≥0) : Continuous (dilate (n := n) v) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp
    continuous_subtype_val)

end LeanGateway
