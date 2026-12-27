import BtcLean.Impl.ISA.RV64.Chain.FlagTree
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The map of script flag exceptions in memory

  A node has 72 bytes. The links are at the offsets 16 and 24, the hash is at
  32 and the flags are at 64.

  Checked claims:
  * `FlagTree.At.frozen`: a tree in memory survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.FlagTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {m heap : Memory} {s a : Word} {t : FlagTree}
  {best : Option FlagRow} {e : FlagRow}

/-- The bytes of a node behind its links. The header of the map at `s` is not
a node. -/
structure RowAt (p : Permissions) (s : Word) (e : FlagRow) (m : Memory) : Prop where
  /-- The node. -/
  given : Given p 8 (e.1, 72)
  /-- It is not the header. -/
  off : e.1 ≠ s
  /-- The key. -/
  key : Spells (e.1 + 32#64) e.2.1.bytes m
  /-- The flags. -/
  value : readLE m (e.1 + 64#64) 4 = (Spend.coreFlagWord e.2.2).zeroExtend 64

/-- A node survives changes of writable bytes. -/
theorem RowAt.frozen (h : RowAt p s e m) (keep : Frozen p m heap) : RowAt p s e heap := by
  refine ⟨h.given, h.off, fun i lt => ?_, (h.given.field keep 64 4 (by decide)).trans h.value⟩
  have small : i < 32 := by rwa [Hash256.bytes, Hash256.length_val] at lt
  have := h.given.byte keep (i := 32 + i) (by omega)
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this.trans (h.key i lt)

/-- Every node of the tree is in memory. -/
def At (p : Permissions) (s : Word) : FlagTree → Memory → Prop
  | nil, _ => True
  | node a key flags left right, m => RowAt p s (a, key, flags) m ∧
    readLE m (a + 16#64) 8 = left.root ∧ readLE m (a + 24#64) 8 = right.root ∧
    left.At p s m ∧ right.At p s m

/-- A tree survives changes of writable bytes. -/
theorem At.frozen (h : t.At p s m) (keep : Frozen p m heap) : t.At p s heap := by
  induction t with
  | nil => trivial
  | node a key flags left right one two =>
    obtain ⟨row, l, r, first, second⟩ := h
    exact ⟨row.frozen keep, (row.given.field keep 16 8 (by decide)).trans l,
      (row.given.field keep 24 8 (by decide)).trans r, one first, two second⟩

/-- The address `a` is the one of the node `best`, or else the header. -/
def Best (p : Permissions) (s : Word) : Option FlagRow → Word → Memory → Prop
  | none, a, _ => a = s
  | some e, a, m => a = e.1 ∧ RowAt p s e m

/-- The found node survives changes of writable bytes. -/
theorem Best.frozen (h : Best p s best a m) (keep : Frozen p m heap) : Best p s best a heap := by
  cases best with
  | none => exact h
  | some e => exact ⟨h.1, h.2.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain.FlagTree
