import BtcLean.Impl.ISA.X86.EvalLegacyDecision

/-!
  # Stack slots at the x86-64 SignatureHash decision

  The writer needs both the original method byte and its low five
  bits. The special result uses the same saved output pointer and
  stack guard as the ordinary path.

  Checked claims:
  * The frame records the original index, full hash type, base type,
    output pointer and thread guard in separate slots.
  * Each of the six saved registers can be recovered for the return.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {i : Nat} {method : UInt8} {offset : Word}

/-- Both branches can recover the original argument values and guard
from the same local slots. -/
theorem AtChoice.slots (h : AtChoice p base sp s i method t offset) :
    (readLE t.mem (sp + 24) 4).truncate 32 = (s.regs 1).truncate 32 ∧
    (readLE t.mem (sp + 44) 4).truncate 32 = (s.regs 8).truncate 32 ∧
    (readLE t.mem (sp + 68) 4).truncate 32 = (baseType method).truncate 32 ∧
    readLE t.mem (sp + 48) 8 = s.regs 7 ∧
    readLE t.mem (sp + 728) 8 = readLE s.mem (s.fsBase + 40) 8 := by
  simp (disch := decide) only [h.stores, maskedFrame, saved, locals, DisjointRead.read_field,
    Scan.read_eight, Btcd.RiscV.readLE_store32, and_self]

/-- The six slots above the local area retain the original callee-saved
register values in the order used by the epilogue. -/
theorem AtChoice.saves (h : AtChoice p base sp s i method t offset) :
    readLE t.mem (sp + 744) 8 = s.regs 3 ∧ readLE t.mem (sp + 752) 8 = s.regs 5 ∧
    readLE t.mem (sp + 760) 8 = s.regs 12 ∧ readLE t.mem (sp + 768) 8 = s.regs 13 ∧
    readLE t.mem (sp + 776) 8 = s.regs 14 ∧ readLE t.mem (sp + 784) 8 = s.regs 15 := by
  simp (disch := decide) only [h.stores, maskedFrame, saved, locals, spills,
    DisjointRead.read_field, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
