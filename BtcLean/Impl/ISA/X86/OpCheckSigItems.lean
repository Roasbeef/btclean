import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The stack slots of btcd's CHECKSIG opcode on x86-64

  The engine holds the header of the data stack at the offset 288. The opcode
  removes two items and stores its result in the lower one of the two slots.
  So the stack never grows beyond its capacity.

  Checked claims:
  * The callees of the opcode see the same slots.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The stack header of the engine at `vm`. The table at `main` has `cap`
slots, and the opcode stores its result in the slot `n`. -/
structure Items (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (m : Memory)
    (vm main : Word) (n cap : Nat) : Prop where
  /-- The address of the table. -/
  table : Source p H a m (vm + 288) 8 ∧ readLE m (vm + 288) 8 = main
  /-- The routine may write the length. -/
  count : GoOwned p H a I (vm + 296) 8 m
  /-- The capacity. -/
  limit : Source p H a m (vm + 304) 8 ∧ readLE m (vm + 304) 8 = word cap
  /-- The slot of the result exists. -/
  room : n < cap
  /-- The capacity is small. -/
  small : cap < 2 ^ 31
  /-- The routine may write the slot of the result. -/
  slot : GoOwned p H a I (main + word (24 * n)) 24 m
  /-- The slot is not the length. -/
  apart : DisjointRead (vm + 296) 8 (main + word (24 * n)) 24

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m start heap : Memory}
  {vm main g : Word} {n cap k d top cost : Nat}

/-- The slots as seen by a callee. -/
theorem Items.within (h : Items p H a I m vm main n cap) (f : GoFrame p H a g J start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Items p H (a.callee k d top) I m vm main n cap :=
  { h with
    table := ⟨h.table.1.callee f.held deep fits, h.table.2⟩
    count := h.count.callee f deep fits
    limit := ⟨h.limit.1.callee f.held deep fits, h.limit.2⟩
    slot := h.slot.callee f deep fits }

/-- The slots after steps that keep the header. -/
theorem Items.after {rs : List (Word × Nat)} (h : Items p H a I m vm main n cap)
    (e : GoEffect p writerAssert H a.sp rs cost m heap) (left : Clear rs (vm + 288) 8)
    (right : Clear rs (vm + 304) 8) : Items p H a I heap vm main n cap :=
  have still {b : Word} {k : Nat} (h : Source p H a m b k) : Source p H a heap b k :=
    ⟨h.1, h.2.1.mono fun _ s => s.grown e.grown, h.2.2⟩
  { h with
    table := ⟨still h.table.1, (e.read h.table.1.2.1 left).trans h.table.2⟩
    count := h.count.after e.grown
    limit := ⟨still h.limit.1, (e.read h.limit.1.2.1 right).trans h.limit.2⟩
    slot := h.slot.after e.grown }

/-- The slots and the length after steps that write only the frame. -/
theorem Items.kept {L : Layout} {sp : Word} {depth : Nat} {l : Segwit.Fields}
    (h : Items p H ⟨sp, depth, L.top⟩ I m vm main n cap)
    (k : Kept p H L sp g depth J start m l cost heap) :
    Items p H ⟨sp, depth, L.top⟩ I heap vm main n cap ∧
      readLE heap (vm + 296) 8 = readLE m (vm + 296) 8 :=
  ⟨h.after k.effect (k.clear h.table.1) (k.clear h.limit.1), k.word (.owned h.count)⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
