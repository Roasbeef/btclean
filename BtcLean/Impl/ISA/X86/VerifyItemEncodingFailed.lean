import BtcLean.Impl.ISA.X86.VerifyItemEncodingSignature
import BtcLean.Impl.ISA.X86.EvalStrictFailure
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagFailed

/-!
  # Returning the DER error to EvalScript on x86-64 with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The checked helper RET reaches +13704 with EAX zero and the original DER error.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- A rejected encoding skips both the key call and the checker,
preserving error 23 through the actual helper return. -/
theorem EncodingReturned.itemFail
    (run : EncodingReturned flags signature ptr array s t)
    (h : ItemEncodingInput flags signature key array ptr address s)
    (frame : EncodingFrame s.mem) (bad : encodingAccepted flags signature = false) :
    ∃ u, Returns permissions t (· = u) ∧ CheckedTrace permissions t u ∧
      u.pc = coreAMD64EvalScriptBase + 13704 ∧ u.fsBase = 0x6000 ∧ u.mem = t.mem ∧
      u.regs 4 = sp - 32 ∧ u.regs 5 = sp + 1840 ∧ u.regs 0 = 0 ∧
      readLE u.mem (registers 9) 4 = 23 := by
  have saved := run.saved frame
  obtain ⟨n, count, short⟩ := saved.count
  have ex := executable (a := coreAMD64EvalCheckSigBase) (n := coreAMD64EvalCheckSig.size)
    (by decide) (by decide +kernel)
  have image := Eval.preserve run.trace h.check ex
  obtain ⟨_, z, path, pc, tls, mem, top, zero⟩ :=
    Eval.Strict.failEncoding (fs := t.fsBase) (f := t.flags) image ex run.frame.1
      (by rw [run.value, bad]; rfl) (readable (by decide)) count short
  rw [← run.pc] at path
  have trace : CheckedTrace permissions t z := path
  have fs := tls.trans run.frame.2.1
  obtain ⟨before, u, steps, decoded, ret, dest, same, thread, stack, bit, _, bp, _⟩ :=
    Eval.Checker.leave (f := z.flags) (fs := z.fsBase) (Eval.preserve trace image ex) ex
      top (readable (by decide)) (by rw [fs]; exact readable (by decide))
      (by rw [mem, fs, saved.guard]) (by rw [mem, saved.link]; decide)
  rw [← pc] at steps
  rw [mem, saved.link] at dest
  rw [mem, saved.bp] at bp
  exact ⟨u, ⟨before, u, trace.trans steps, decoded, ret, rfl⟩, (trace.trans steps).tail ret,
    dest, thread.trans fs, same.trans mem, stack, bp, bit.trans zero,
    by rw [same, mem, run.error bad]⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
