import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.RV64.EngineHeaders

/-!
  # The key table of btcd's opcodeCheckMultiSig

  The first loop of the opcode moves the keys from the main stack to a table.
  The key next to the top goes to the first row.

  Checked claims:
  * The rows survive a stretch that spares the table.
  * A store of the next slice adds one row.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first rows of a table hold the slices of the items, from the last item
to the first. -/
def Rows (table : Word) (items : List Item) (i : Nat) (m : Memory) : Prop :=
  ∀ j x, j < i → items.reverse[j]? = some x →
    SliceAt m (table + word (24 * j)) x.ptr (word x.bytes.length) (word x.cap)

variable {H : GoHeap} {sp table : Word} {i n cost : Nat} {items : List Item} {m heap : Memory}
  {rs : List (Word × Nat)}

/-- The rows survive a stretch that spares the table. -/
theorem Rows.spent (rows : Rows table items i m) (s : GoSpent H sp rs cost m heap)
    (own : Span (H.Safe sp m) table n) (fits : 24 * i ≤ n) (clear : Clear rs table n) :
    Rows table items i heap := by
  intro j x lt at_
  obtain ⟨one, two, three⟩ := rows j x lt at_
  have keep (off : Nat) (le : off + 8 ≤ 24) :
      readLE heap (table + word (24 * j) + BitVec.ofNat 64 off) 8 =
        readLE m (table + word (24 * j) + BitVec.ofNat 64 off) 8 := by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact s.read (own.field _ 8 (by omega)) (clear.field _ 8 (by omega))
  exact ⟨(keep 0 (by decide)).trans one, (keep 8 (by decide)).trans two,
    (keep 16 (by decide)).trans three⟩

/-- A store of the next slice adds one row. -/
theorem Rows.add {x : Item} (rows : Rows table items i m)
    (writes : Changes [(table + word (24 * i), 24)] m heap) (at_ : items.reverse[i]? = some x)
    (slice : SliceAt heap (table + word (24 * i)) x.ptr (word x.bytes.length) (word x.cap))
    (small : 24 * i + 24 < 2 ^ 32) : Rows table items (i + 1) heap := by
  intro j y inside found
  rcases Nat.lt_succ_iff_lt_or_eq.mp inside with before | rfl
  · have gap (off : Nat) (le : off + 8 ≤ 24) :
        readLE heap (table + word (24 * j) + BitVec.ofNat 64 off) 8 =
          readLE m (table + word (24 * j) + BitVec.ofNat 64 off) 8 := by
      rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
      exact writes.read (.single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))
    obtain ⟨one, two, three⟩ := rows j y before found
    exact ⟨(gap 0 (by decide)).trans one, (gap 8 (by decide)).trans two,
      (gap 16 (by decide)).trans three⟩
  obtain rfl : x = y := Option.some.inj (at_.symm.trans found)
  exact slice

end BtcLean.Impl.ISA.Multisig
