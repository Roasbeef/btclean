import BtcLean.Impl.ISA.RV64.ExecutePatternMove

/-!
  # The checked return of the signature push

  Checked claims:
  * The encoder restores the saved output and returns to the
    original removal helper.
  * The next call reloads the complete program and supplies both
    slices to the linked deletion loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {ptr total : Word}

/-- The encoder returns the exact pointer, encoded length and
capacity from its three saved result words. -/
theorem patternReturn (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (read : Span p.readable sp 88) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64RemoveSignatureBase + 68)
    (head : readLE m (sp + 80) 8 = ptr) (len : readLE m (sp + 64) 8 = total)
    (cap : readLE m (sp + 72) 8 = total) :
    RunToRet (some p) ⟨btcdRV64PushEncodingBase + 300, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveSignatureBase + 68 ∧ t.mem = m ∧
      t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧
      t.regs 11 = total ∧ t.regs 12 = total) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64PushEncodingBase
      btcdRV64PushEncoding.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, saved, head, len, cap]
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_⟩
  · exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  · simpa using Spend.rvSlot (off := 0) (n := 8) read aligned (by decide) (by decide)
      (by decide)
  · simp

/-- The caller supplies its saved locking script followed by the
whole signature push, including its length prefix. -/
theorem patternFind (mapped : Mapped btcdRV64RemoveSignatureBase btcdRV64RemoveSignature m)
    (ex : TextAccess p btcdRV64RemoveSignatureBase btcdRV64RemoveSignature.size)
    (read : Span p.readable sp 88) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (program : SliceAt m (sp + 64) 0x9000 25 25) :
    CheckedArrives p ⟨btcdRV64RemoveSignatureBase + 68, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase ∧ t.regs 1 = btcdRV64RemoveSignatureBase + 84 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0x9000 ∧ t.regs 11 = 25 ∧
      t.regs 12 = 25 ∧ t.regs 13 = r 10 ∧ t.regs 14 = r 11 ∧ t.regs 15 = r 12 ∧
      t.mem = m) := by
  obtain ⟨ptr, len, cap⟩ := program
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ptr len cap
  rv_block mapped
  rw [stack]
  refine ⟨?_, ?_, ?_, _, .refl, rfl, rfl, stack, rfl, ptr, len, cap, rfl, rfl, rfl, rfl⟩ <;>
    exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Execute
