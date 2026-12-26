import BtcLean.Impl.ISA.X86.SigAddFrame
import BtcLean.Impl.ISA.X86.SigAddOpcode
import BtcLean.Impl.ISA.X86.TreePathSupplies

/-!
  # What the linked program and the runtime provide for a tapscript on x86-64

  Besides the parts for the commitment of a script path, a tapscript needs the code of its own
  signature opcodes and the bounds for them. These facts are about the memory before NewEngine
  runs.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Loop (Fees Prices)
open BtcLean.Impl.ISA.X86.SigAdd (addCost addText)
open BtcLean.Impl.ISA.X86.Taproot (CallTools)
open BtcLean.Script (tapleafHash)

/-- What the linked program and the runtime provide for Execute on a spend by the tapscript
`script`. The witness has the given annex. -/
structure LeafSupplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need call extra most : Nat)
    (annex : Option (List UInt8)) (script : List UInt8) : Prop extends
    TreeSupplies p lib H a f I m body base F need call extra most where
  /-- The code and the calls of the signature check. -/
  tools : CallTools p lib H (8 + f.stack) I m f.stack call most
  /-- The code of OP_CHECKSIGADD. -/
  add : Linked p I m addText
  /-- The runtime appends to the list of scripts. -/
  grows : PayToHash.Grows p lib H f.stack
  /-- No object lies at the address zero. -/
  zero : ¬p.readable 0
  /-- A call of the library may use at least two words of the stack. -/
  wide : 16 ≤ f.stack
  /-- The services accept every item of the stack. -/
  items : 520 ≤ most
  /-- The bounds for one opcode of the tapscript. -/
  leafPrice : ∀ j : Job, j.p = p → j.H = H →
    (∀ J heap, j.extra J heap → Spend.TxRead.body heap (j.pl.vm + 8) = body) →
    j.ctx.script = script → need ≤ j.need → base ≤ j.fee → Prices j f
  /-- The bound for a signature check at every position. -/
  check : ∀ pos,
    Taproot.checkCost H call ⟨tapleafHash 0xc0 script, 0, pos⟩ annex + H.charge 1 ≤ base ∧
    addCost H call ⟨tapleafHash 0xc0 script, 0, pos⟩ annex ≤ base

end BtcLean.Impl.ISA.X86.WitnessTree
