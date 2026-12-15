import BtcLean.Impl.ISA.RV64.ExecuteFindReturn

/-!
  # The RV64 change indication in removeSignature

  Checked claims:
  * Comparing the returned length with the saved original yields the
    actual deletion flag and preserves all three slice words.
  * The checked return reaches the base verifier's +54 continuation.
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

variable {idx : Nat} {flag ptr : Word}

variable {cut len : Nat}

/-- The final comparison distinguishes the four retained bytes on
deletion from the unchanged 25 bytes. The verifier receives the slice
and the Boolean through the original return link. -/
theorem removalReturn {changed : Bool}
    (mapped : Mapped btcdRV64RemoveSignatureBase btcdRV64RemoveSignature m)
    (ex : TextAccess p btcdRV64RemoveSignatureBase btcdRV64RemoveSignature.size)
    (read : Span p.readable sp 88) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64BaseSigVerifierVerifyBase + 54)
    (original : readLE m (sp + 72) 8 = 25)
    (len : r 11 = if changed then 4 else 25) :
    RunToRet (some p) ⟨btcdRV64RemoveSignatureBase + 84, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 54 ∧ t.mem = m ∧
      t.regs 2 = sp + 56 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = (if changed then 1 else 0)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64RemoveSignatureBase
      btcdRV64RemoveSignature.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, saved, original]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_, by decide, ?_⟩
  · simpa using Spend.rvSlot (off := 0) (n := 8) read aligned (by decide) (by decide)
      (by decide)
  · cases changed <;> simp [len]

end BtcLean.Impl.ISA.RV64.Execute
