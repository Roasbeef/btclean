import BtcLean.Impl.ISA.X86.Parse.Parsed

/-!
  # The locals of Core's witness loop on x86-64

  The loop over the items of one witness stack keeps its values in the locals of
  the transaction reader.

  Checked claims:
  * `ItemSlots.copied`: the locals keep their values with their bytes.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {r : Nat → Word} {h e : Word} {goal n : Nat} {m heap : Memory}

/-- The locals of the transaction reader that the loop over the items of the
witness stack with its header at `h` uses. The next item is at `e`. -/
structure ItemSlots (r : Nat → Word) (h e : Word) (goal n : Nat) (m : Memory) : Prop where
  /-- The argument. -/
  pair : readLE m (r 4 - 304#64) 8 = r 7
  /-- The place of the next item. -/
  item : readLE m (r 4 - 296#64) 8 = e
  /-- The input, which has the stack 80 bytes behind its start. -/
  input : readLE m (r 4 - 288#64) 8 = h - 80#64
  /-- The end of the batch. -/
  goal : readLE m (r 4 - 280#64) 8 = BitVec.ofNat 64 goal
  /-- The number of items. -/
  count : readLE m (r 4 - 264#64) 8 = BitVec.ofNat 64 n

/-- The locals keep their values with their bytes. -/
theorem ItemSlots.copied (s : ItemSlots r h e goal n m)
    (same : Copy m heap (r 4 - 304#64) (r 4 - 304#64) 48) : ItemSlots r h e goal n heap := by
  obtain ⟨one, two, three, four, five⟩ := s
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Parse
