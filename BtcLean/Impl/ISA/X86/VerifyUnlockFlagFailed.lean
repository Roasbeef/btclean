import BtcLean.Impl.ISA.X86.VerifyUnlockFlagSignature
import BtcLean.Impl.ISA.X86.EvalStrictFailure

/-!
  # Returning the DER error to EvalScript on x86-64

  The failure path uses the saved interpreter link and inline
  script object. It skips the virtual checker and leaves both
  stack entries for the verifier cleanup.

  Checked claims:
  * The checked helper RET reaches +13704 with EAX zero and the original DER error.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

/-- Reads in the caller above the nested encoding frame suffice
to restore the original stack guard and saved frame pointer. -/
structure EncodingFrame (m : Memory) : Prop where
  /-- The active script object has inline storage. -/
  count : ∃ n, readLE m (helperSP + 76) 4 = word n ∧ n ≤ 28
  /-- The helper saved the actual verifier guard. -/
  guard : readLE m (helperSP + 120) 8 = readLE m (0x6000 + 40) 8
  /-- The saved RBP points at the interpreter frame. -/
  bp : readLE m (helperSP + 144) 8 = sp + 1840
  /-- The return link resumes after the checked interpreter CALL. -/
  link : readLE m (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704
  /-- The alternate stack is empty. -/
  alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0

/-- The nested encoding call preserves the active interpreter fields
and saved link on either outcome. -/
theorem EncodingReturned.saved
    (run : EncodingReturned flags signature ptr array s t) (h : EncodingFrame s.mem) :
    EncodingFrame t.mem := by
  have kept (a : Word) (n : Nat) (low : DisjointRead findSP 192 a n)
      (status : DisjointRead (registers 9) 4 a n) :
      readLE t.mem a n = readLE s.mem a n :=
    run.reads _ _ low (fun _ => status)
  constructor
  all_goals simp (disch := apply separate <;> decide) only [kept]
  · exact h.count
  · exact h.guard
  · exact h.bp
  · exact h.link
  exact h.alt

/-- A rejected encoding skips both the key call and the checker,
preserving error 23 through the actual helper return. -/
theorem EncodingReturned.fail
    (run : EncodingReturned flags signature ptr array s t)
    (h : EncodingInput flags signature key array ptr address s)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
