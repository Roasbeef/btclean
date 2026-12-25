import BtcLean.Impl.ISA.RV64.MultisigBlock

/-!
  # The first loop of btcd's RV64 opcodeCheckMultiSig

  The first loop moves the keys from the main stack to a table. The key next to
  the top goes to the first row.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages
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

/-- The words of the frame that no loop changes. -/
def fixedWords (c : Call) : List (Nat × Word) :=
  [(0, c.back), (640, c.vm), (352, c.vm + 288), (232, word c.keys.length), (600, c.outer)]

/-- The head of the loop after `i` keys. The table has room for `room` rows. -/
structure Taking (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (table : Word) (room cost i : Nat) (s : State) : Prop where
  /-- Execution is at the head of the loop. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 476
  /-- The frame and the goroutine. -/
  base : s.regs 2 = sp ∧ s.regs 27 = c.thread
  /-- The number of keys and the number of rows in use. -/
  counts : s.regs 6 = word c.keys.length ∧ s.regs 8 = word i ∧ s.regs 9 = word i
  /-- The table. -/
  rows : s.regs 10 = table ∧ s.regs 12 = word room
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start (c.below + (c.sigs.length + 2 + (c.keys.length - i)))
    (c.ops + c.keys.length) cost (fixedWords c) s.mem
  /-- The table belongs to the opcode. -/
  block : Block p H I sp c.vm depth table (24 * room) s.mem
  /-- The keys that were taken. -/
  taken : Rows table c.keys i s.mem
  /-- The limits of the loop. -/
  limit : i ≤ c.keys.length ∧ c.keys.length ≤ room ∧ room ≤ 20

end BtcLean.Impl.ISA.RV64.Multisig
