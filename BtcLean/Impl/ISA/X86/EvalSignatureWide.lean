import BtcLean.Impl.ISA.X86.EvalSignatureSecond
import BtcLean.Impl.ISA.X86.StoreWord
import BtcLean.Impl.ISA.MemmoveImage

/-!
  # The linked PUSHDATA2 branch measures the signature length

  The two-byte field fits in the direct script. The builder places its
  address in R12 and saves the measured length in R13 before calling
  the same import with an empty suffix.

  Checked claims:
  * The direct path moves zero bytes from the end to two bytes later.
  * The checked transfer pushes the +677 link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n : Nat}

/-- The signature bounds and direct count one reach the import with
a zero count and the measured length in R13. -/
theorem wideCall
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (rsp : r 4 = sp) (dst : r 3 = script) (obj : r 5 = array)
    (slot : UserSpan p.readable array 16)
    (start : readLE m array 8 = data) (stop : readLE m (array + 8) 8 = data + word n)
    (size : readLE m (script + 28) 4 = 1) (read : UserSpan p.readable (script + 28) 4)
    (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + 429, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64BuildSignatureScriptBase + 677) ∧
      t.regs 4 = sp - 8 ∧ t.regs 3 = script ∧ t.regs 5 = array ∧
      t.regs 12 = script + 1 ∧ t.regs 13 = word n ∧
      t.regs 7 = script + 3 ∧ t.regs 6 = script + 1 ∧ t.regs 2 = 0) := by
  have len : data + word n - data = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  simp only [dst, obj, zeroAdd, addZero, start, stop, len, size]
  refine ⟨read, Spend.xSlot slot (by decide), ?_, ?_⟩
  · simpa using slot.field 0 8 (by decide)
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_block code
  x86_block code
  simp only [rsp, dst, zeroAdd]
  refine ⟨link, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, dst, obj, ?_, rfl, ?_, ?_, rfl⟩
  all_goals first
    | change 1#64 + script = script + 1; exact BitVec.add_comm _ _
    | change 1#64 + (script + 2) = script + 3
      rw [← BitVec.add_assoc, BitVec.add_comm 1#64 script, BitVec.add_assoc]
      rfl

end BtcLean.Impl.ISA.X86.Eval.Signature
