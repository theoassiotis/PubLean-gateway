module

public import LeanGateway.Statements
public import Mathlib.Order.Fin.Tuple

@[expose] public section

namespace LeanGateway

private theorem partition_site_index_le {n : ℕ} (y : DChamber n) (i : Fin n) : i.val ≤ y.val i := by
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

private theorem shifted_sites_monotone {n : ℕ} (y : DChamber n) :
    Monotone (fun i : Fin n => y.val i - i.val) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi := y.property (Fin.castSucc_lt_succ (i := i))
    have hbase := partition_site_index_le y i.castSucc
    have hnext := partition_site_index_le y i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

/-- The paper's padded partitions and strictly increasing particle sites are equivalent. -/
def partitionCoordinatesEquiv (n : ℕ) : PaddedPartition n ≃ DChamber n where
  toFun p := ⟨fun i => p.val i.rev + i.val, by
    intro i j hij
    change p.val i.rev + i.val < p.val j.rev + j.val
    have hp := p.property (Fin.rev_le_rev.mpr hij.le)
    have hi : i.val < j.val := hij
    omega⟩
  invFun y := ⟨fun i => y.val i.rev - i.rev.val, by
    intro i j hij
    exact shifted_sites_monotone y (Fin.rev_le_rev.mpr hij)⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    simp
  right_inv y := by
    apply Subtype.ext
    funext i
    change y.val i.rev.rev - i.rev.rev.val + i.val = y.val i
    simp only [Fin.rev_rev]
    exact Nat.sub_add_cancel (partition_site_index_le y i)

 
theorem partition_coordinates : PartitionCoordinates := by
  intro n
  exact ⟨partitionCoordinatesEquiv n, fun _ _ => rfl⟩

end LeanGateway
