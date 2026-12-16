import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseAdvance
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureFields
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReaderEpilogue

/-!
  # A successful EvalScript with a false top element

  EvalScript clears its error word when it finishes without an opcode
  error. VerifyScript still has to interpret the empty top element.

  Checked claims:
  * The completed execution writes zero to the status word, frees
    the reader and returns one to the original verifier caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable)
open BtcLean.Impl.ISA.SpendImages

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A successful locking return with its original caller and image.
Only the final status word changes after the loop. -/
def NormalExit (hash : List UInt8) (z out : State) : Prop :=
  (∃ start back, CheckedTrace permissions z start ∧
    start.pc = coreRV64EvalScriptBase + 538 ∧
    DeleteAt (reader 20) 20 (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (fun u => u = out)) ∧
  out.pc = coreRV64VerifyScriptBase + 328 ∧ out.regs 10 = 1 ∧
  (∃ r, Caller r out.mem ∧ GetOp.Restored r out.regs) ∧ ImageAt hash out.mem ∧
  (readLE out.mem 0x4000 4).truncate 32 = 0 ∧ out.mem = storeLE 4 z.mem 0x4000 0

/-- The successful return clears the error word and releases the last
reader even with a false top element. -/
theorem Caller.normalExit (caller : Caller r z.mem) (image : ImageAt hash z.mem)
    (size : hash.length = 20)
    (next : CheckedArrives permissions z (fun a => a.pc = coreRV64EvalScriptBase + 11122 ∧
        a.regs 2 = child sp ∧ a.regs 3 = r 3 ∧ a.regs 4 = r 4 ∧ a.regs 19 = r 16 ∧
        a.mem = z.mem))
    (alt : readLE z.mem (child sp + 336) 8 = 0) (last : readLE z.mem (child sp + 344) 8 = 0)
    (vec : Core.Output.Header z.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20)) :
    ∃ out, NormalExit hash z out := by
  obtain ⟨a, path, loc, stack, global, thread, err, mem⟩ := next
  obtain ⟨u, args, rfl⟩ := caller.call
  obtain ⟨_, link, _, _, _, _, _, _, status, _⟩ := args
  change u.regs 16 = 0x4000 at status
  have output : Eval.Output permissions (child sp) (u.regs 16) 4 := by
    rw [status]
    exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
      away (by decide)⟩
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨rs, ready, top, gp, tp, bit, first, stop⟩ :=
    Eval.successReady mapped ex (readable (by decide)) (by decide) alt last
      (fun _ => output) stack global thread err
  rw [← loc, Eval.clearError, status, ite_eq_right (by decide)] at ready
  let start := State.mk (coreRV64EvalScriptBase + 538) rs (storeLE 4 z.mem 0x4000 0)
  have trace : CheckedTrace permissions z start := path.trans (by
    change CheckedTrace permissions a start
    change CheckedTrace permissions ⟨a.pc, a.regs, a.mem⟩ start
    rw [mem]
    exact ready)
  have current := image.trace trace
  have now : Caller u.regs start.mem := caller.status 0
  have gap : DisjointRead 0x4000 4 (child sp + 312) 24 := away (by decide)
  have head : Core.Output.Header start.mem (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) := vec.after fun i hi => (gap.field i 8 hi).read_store ..
  obtain ⟨back, drop, prior, out, run, ret, step, pc, restore, ok, same⟩ :=
    now.releaseReader (s := start) current size rfl top gp tp first stop head
  refine ⟨out, ⟨start, back, trace, rfl, drop, prior, out, run, ret, step, rfl⟩,
    pc.trans link, ok.trans bit, ⟨u.regs, same.symm ▸ now, restore⟩,
    (drop.image current).trace (run.tail step), ?_, same⟩
  rw [same]
  exact readLE_store32 z.mem 0x4000 0

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
