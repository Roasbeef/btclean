import BtcLean.Impl.ISA.X86.EvalSignatureSpace
import BtcLean.Impl.ISA.Spend.SignatureCapacity

/-!
  # Growing a script for a large signature push

  Above 28 bytes the new allocation includes half the total as slack.
  The checked transfer binds that exact word to the prevector's
  change-capacity helper and saves the +494 return.

  Checked claims:
  * SHR ESI and the subsequent ADD compute the common capacity word.
  * The direct object and the measured source pointers reach the callee.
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
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The linked shift and addition supply the exact allocation request.
The helper receives the script object and the saved +494 link. -/
theorem growCall
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (top : r 4 = sp) (dst : r 3 = script)
    (size : r 0 = word n) (large : 28 < n) (limit : n ≤ 523)
    (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + 480, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64PrevectorChangeBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64BuildSignatureScriptBase + 494) ∧
      t.regs 4 = sp - 8 ∧ t.regs 3 = script ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 7 = script ∧ t.regs 6 = word (Spend.signatureCapacity n)) := by
  have total := (Spend.signatureWord (Nat.le_trans limit (by decide))).1
  have cap := (Spend.signatureWord (Spend.signatureCapacity_bounds large limit).2.1).1
  x86_block code
  have sum := (BitVec.add_comm (word n >>> 1) (word n)).trans
    (Spend.signatureCapacity_word limit)
  simp only [top, dst, size, total, sum, cap]
  exact ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, dst, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
