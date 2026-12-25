import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.X86.WitnessStartCode

/-!
  # The witness and the program of an input on x86-64
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- The inputs of the function. The engine has the words `v`. The last item of the
witness is the first one of the list. -/
structure Given (p : Permissions) (I : Word → Prop) (m : Memory) (wit : Word) (v : Setup)
    (program : List UInt8) (items : List Item) : Prop where
  /-- The list is full with two scripts, or it has a free row. -/
  space : (v.count = 2 ∧ v.limit = 2) ∨ (v.count < v.limit ∧ v.limit < 2 ^ 31)
  /-- The list is aligned. -/
  lined : v.list.toNat % 8 = 0
  /-- Its entries. -/
  old : Span (Seen p I) v.list (24 * v.count)
  /-- There is a program. -/
  some' : v.data ≠ 0
  /-- Its size. -/
  size : v.size = program.length ∧ program.length < 2 ^ 63
  /-- Its bytes. -/
  program : Span (Seen p I) v.data program.length ∧ Stored v.data program m
  /-- The witness. -/
  witness : Witnessed p I m wit items
  /-- btcd reads at most 4,000,000 items, and its stack is not too deep. -/
  few : items.length < 2 ^ 29 ∧ v.items ≤ 1000

/-- The inputs keep their values. -/
theorem Given.kept {p : Permissions} {I : Word → Prop} {m heap : Memory} {wit : Word} {v : Setup}
    {program : List UInt8} {items : List Item} (h : Given p I m wit v program items)
    (same : ∀ x, I x → heap x = m x) : Given p I heap wit v program items :=
  { h with
    program := ⟨h.program.1, fun i lt =>
      (same _ (h.program.1.2 i lt).2).trans (h.program.2 i lt)⟩
    witness := h.witness.kept fun x mem => ⟨mem, same x mem⟩ }

end BtcLean.Impl.ISA.X86.WitnessStart
