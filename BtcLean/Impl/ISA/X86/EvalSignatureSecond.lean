import BtcLean.Impl.ISA.X86.EvalSignatureEnter

/-!
  # The one-byte length after OP_PUSHDATA1

  The script already contains the first marker. The builder reloads
  the signature bounds, saves the low length byte and calls the same
  insertion routine with a pointer to the new end.

  Checked claims:
  * The RBP vector supplies the length and RBX supplies direct size one.
  * The second reference points to the saved length byte and links to +363.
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

/-- The builder stores one length byte and pushes its second link. -/
def secondSaved (m : Memory) (sp : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 1 m (sp + 5) (word n)) (sp - 8)
    (coreAMD64BuildSignatureScriptBase + 363)

/-- A script of size one reaches the second insertion with the
actual signature length measured from the vector at RBP. -/
theorem secondCall
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (rsp : r 4 = sp) (dst : r 3 = script) (obj : r 5 = array)
    (slot : UserSpan p.readable array 16)
    (start : readLE m array 8 = data) (stop : readLE m (array + 8) 8 = data + word n)
    (size : readLE m (script + 28) 4 = 1) (read : UserSpan p.readable (script + 28) 4)
    (write : UserSpan p.writable (sp + 5) 1) (link : UserSpan p.writable (sp - 8) 8)
    (gap : DisjointRead (sp + 5) 1 (script + 28) 4) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + 317, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64PrevectorInsertBase ∧ t.fsBase = fs ∧
      t.mem = secondSaved m sp n ∧ t.regs 4 = sp - 8 ∧
      t.regs 3 = script ∧ t.regs 5 = array ∧ t.regs 7 = script ∧
      t.regs 6 = script + 1 ∧ t.regs 2 = sp + 5) := by
  have len : data + word n - data = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  simp only [rsp, obj, zeroAdd, addZero, start, stop, len]
  refine ⟨Spend.xSlot slot (by decide), ?_, write, ?_⟩
  · simpa using slot.field 0 8 (by decide)
  have saved := code.afterStore 1 (word n) (Payload.textAway write ex)
  x86_block saved
  simp only [dst, zeroAdd, gap.read_store, size]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block saved
  simp only [rsp, dst, zeroAdd, addZero]
  exact ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, dst, obj, rfl, rfl, rfl⟩

/-- The second insertion returns to a direct jump to payload setup. -/
theorem secondJump
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + 363, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64BuildSignatureScriptBase + 90 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs = r) := by
  x86_block code
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
