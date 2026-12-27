import BtcLean.Impl.ISA.RV64.Chain.Tips.Ranks

/-!
  # The block index entries for the choice of the best chain

  Core's `FindMostWorkChain` looks at four fixed fields of an entry: the entry of the previous
  block, the height, the number of transactions, and the rank among the candidates. It also looks
  at the status, which has flags for a failed block, for a failed ancestor and for stored data.

  Checked claims:
  * `sound_marked`: an entry with the flag for a failed ancestor is not sound.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The fixed data of the entries at all addresses. -/
structure BlockTree where
  /-- The entry of the previous block, or zero. -/
  prev : Word → Word
  /-- The height, as an unsigned number with 32 bits. -/
  height : Word → Word
  /-- The number of transactions up to the block, or zero if a block is missing. -/
  txs : Word → Word
  /-- The work and the arrival number. -/
  ranks : Ranks

/-- The entry `e` is in the active chain: the chain has it at its height. -/
def BlockTree.Joined (E : BlockTree) (active : List Word) (e : Word) : Prop :=
  active[(E.height e).toNat]? = some e

/-- Neither the block of the entry `e` nor an ancestor has failed as far as its status tells, and
the node has the block. -/
def Sound (s : Word → Word) (e : Word) : Prop := s e &&& 96#64 = 0#64 ∧ s e &&& 8#64 ≠ 0#64

/-- An entry with the flag for a failed ancestor is not sound. -/
theorem sound_marked {s : Word → Word} {e x : Word} (h : s e = x ||| 64#64) : ¬Sound s e := by
  rintro ⟨clear, _⟩
  rw [h] at clear
  bv_decide

end BtcLean.Impl.ISA.RV64.Chain
