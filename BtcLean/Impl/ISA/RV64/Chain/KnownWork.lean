import BtcLean.Consensus.HeaderChain.Valid
import BtcLean.Impl.ISA.RV64.Chain.KnownAt

/-!
  # The work of the chains in btcd's block index

  Checked claims:
  * `work_drop`: a chain has at least as much work as its first blocks.
  * `KnownAt.work_lt`: each known block adds work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g x : Word} {bs : List BtcLean.Block} {k : Nat}

/-- A chain has at least as much work as its first blocks. -/
theorem work_drop (le : k ≤ bs.length) :
    chainWork (C.after (bs.drop k)).headers ≤ chainWork (C.after bs).headers := by
  rw [← after_drop C le]
  conv_rhs => rw [← List.take_append_drop k (C.after bs).headers, chainWork_append]
  exact Nat.le_add_left _ _

/-- Each known block adds work. -/
theorem KnownAt.work_lt (h : KnownAt G C S ks stored g x bs) (limit : C.pow.powLimit < 2 ^ 256)
    (pos : 0 < k) (le : k ≤ bs.length) :
    chainWork (C.after (bs.drop k)).headers < chainWork (C.after bs).headers := by
  obtain ⟨B, bs, rfl⟩ := List.exists_cons_of_length_pos (Nat.lt_of_lt_of_le pos le)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt pos
  rw [Nat.zero_add, List.drop_succ_cons]
  refine (work_drop (Nat.le_of_succ_le_succ (by simpa using le))).trans_lt ?_
  have proof := (powVerdict_eq_none_iff limit).mp (h.block 0 B rfl).passes.work
  exact chainWork_lt_cons_of_proofOfWork ((C.pow.checkProofOfWork_iff _ _).mp proof) _

end BtcLean.Impl.ISA.RV64.Chain
