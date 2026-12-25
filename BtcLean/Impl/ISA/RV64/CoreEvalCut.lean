import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopped

/-!
  # A handler removes the top element and goes on on RV64

  The arithmetic opcodes keep values in registers and in slots of the frame
  while they remove their operands.

  Checked claims:
  * `Stage.cutTop`: after the removal the rest of the stack is in place, and
    these registers and slots have their values.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {vals : List (Nat × Word)} {u : State} {post Q : State → Prop}

/-- The end of the stack moved back by one header, and the registers in
`kept` have their values. A nonempty element has a block to release at
first. -/
def Cut (kept : List Nat) (r : Nat → Word) (m : Memory) (vec head a : Word) (c : Nat)
    (back : Word) (Q : State → Prop) (t : State) : Prop :=
  t.mem = storeLE 8 m (vec + 8#64) head ∧ (∀ j ∈ kept, t.regs j = r j) ∧
    if a = 0 then Q t
    else t.pc = (HeapService.delete).base ∧ t.regs 1 = back ∧ t.regs 10 = a ∧ t.regs 11 = word c

/-- The top header is gone. The block of the element is released. -/
theorem Stage.cutTop (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (hold : EvalHold E u.regs) (regs : Regs vals u.regs) (even : back.toNat % 2 = 0)
    (held : ∀ v ∈ vals, v.1 ∈ saved)
    (run : CheckedArrives p u (Cut (evalKept ++ vals.map (·.1)) u.regs u.mem E.vec
      (nextPlace out rows) row.ptr row.cap back Q))
    (none : ∀ t, Q t → EvalHold E t.regs → Regs vals t.regs → Untouched E [] [] u.mem t.mem →
      Stage H S base start E mine k t.mem n old room last out cap rows [] → Served p lib post t)
    (some : ∀ t, t.pc = back → EvalHold E t.regs → Regs vals t.regs →
      Untouched E [] [] u.mem t.mem →
      Stage H S base start E mine k t.mem n old room last out cap rows [] → Served p lib post t) :
    Served p lib post u := by
  refine h.popped (os := []) (temp := []) (back := back) (Q := Q) fixed even held
    (by simp) (by simp) (by simp) ?_ none some
  obtain ⟨t, path, same, kept, rest⟩ := run
  refine ⟨t, path, ?_, ?_, hold.keep fun j mem => kept j (List.mem_append_left _ mem),
    fun v mem => (kept v.1 (List.mem_append_right _ (List.mem_map_of_mem mem))).trans (regs v mem),
    rest⟩
  · rw [same]
    exact storeLE_changes
  · rw [same, X86.StackReads.eight]

end BtcLean.Impl.ISA.RV64.CoreEval
