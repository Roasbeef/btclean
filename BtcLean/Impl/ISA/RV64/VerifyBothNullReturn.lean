import BtcLean.Impl.ISA.RV64.VerifyBothNullStart
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullReturned

/-!
  # The RV64 signature helper with two null vectors

  The original caller supplies both zero-length headers. The checker
  returns directly along its empty-key branch. The helper publishes
  that result in the interpreter's success byte.

  Checked claims:
  * The linked checker and helper both return with a false signature
    result and preserve the caller's protected memory.
  * The checker is entered and left without copying any key bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

open BtcLean.Script (Flags)

variable {flags : Flags}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The empty key makes the checker return false directly to the
signature helper with the original frame and memory. -/
theorem NullChecker.rejectEmptyKey (h : NullChecker flags hash array t w)
    (call : NullSigCall hash [] address array s t (Bip66.argument flags))
    (size : hash.length = 20) :
    Returns permissions w (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 530 ∧ u.regs 10 = 0 ∧
      GetOp.Restored w.regs u.regs ∧ NullMemory hash t u.mem) := by
  obtain ⟨_, _, _, arg, _, _, _, live⟩ := h.args
  have header := call.keyHeader h.memory.frame
  obtain ⟨a, start, pc, regs, mem⟩ :=
    checkerStartEmpty h.mapped h.access live.1 (arg.symm ▸ header)
      (h.memory.image.field size rfl (by decide)) h.memory.guard
  rw [← h.pc] at start
  have frame : Framed w.mem a.mem deleteFrame 224 :=
    mem.symm ▸ checkerSpills_frame _ w.regs
  exact h.failure size start pc regs (mem.symm ▸ checkerSpills_words _ w.regs)
    (h.memory.after (checkerInside frame))

/-- With an empty key the checker returns straight from its linked entry.
No key bytes are copied, so the only services before it are the zero-count
moves of the builder and the deletion scan. -/
def EmptyKeySigPath (t u : State) : Prop :=
  ∃ done w, NullDeletePath t done ∧ CheckedTrace permissions done w ∧
    w.pc = coreRV64CheckECDSASignatureBase ∧ Returns permissions w (· = u)

/-- On two empty vectors the checker returns false without a key copy and
EvalChecksig resumes the original interpreter with the success byte cleared. -/
theorem NullSigCall.finishEmptyKey
    (h : NullSigCall hash [] address array s t (Bip66.argument flags))
    (size : hash.length = 20) :
    ∃ u v, NullSigResult t u v ∧ EmptyKeySigPath t u := by
  obtain ⟨w, checker⟩ := h.checker size
  obtain ⟨pre, u, run, ret, last, pc, zero, restored, memory⟩ := checker.rejectEmptyKey h size
  obtain ⟨link, _, first, second, _, _, one, args⟩ := checker.args
  have s8 : u.regs 24 = w.regs 24 := restored.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fixed := checker.globals.trans (GlobalRegs.of_restored restored)
  obtain ⟨v, returned⟩ :=
    h.publish size pc (args.restored restored) (s8.trans one) zero fixed memory
  obtain ⟨done, prefixPath, steps⟩ := checker.path
  have words := h.args.2.2.2.2.1
  have bitword := h.context.2.2.2.1
  exact ⟨u, v, ⟨⟨done, w, prefixPath, steps, checker.pc, link, first.trans words.1.symm,
    second.trans words.2.1.symm, args.2.2.1.trans bitword.symm, .inl ⟨pre, u, run, ret, last, rfl⟩⟩,
    pc, zero, memory.frame, returned⟩, done, w, prefixPath, steps, checker.pc,
    pre, u, run, ret, last, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
