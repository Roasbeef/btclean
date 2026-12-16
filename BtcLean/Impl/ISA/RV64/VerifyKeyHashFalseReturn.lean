import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseTop

/-!
  # The RV64 public return after a false CHECKSIG

  The verifier writes its error outside the stack header, the guard
  and the four-slot array. Only that array needs a sized delete.
  The null payload in its first slot has no storage to release.

  Checked claims:
  * Testing the false result returns zero with error two and restores
    the original verifier caller.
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
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the verifier reads the null item, it reports error two,
releases the original array and returns zero to its caller. -/
theorem FalseOutput.finish (h : FalseOutput hash signature key ptr address array v out)
    (size : hash.length = 20) :
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4 [] out
      (fun w => w.pc = regs 1 ∧ GetOp.Restored regs w.regs ∧ w.regs 10 = 0 ∧
        (readLE w.mem 0x4000 4).truncate 32 = 2 ∧
        Keeps live (storeLE 4 out.mem 0x4000 2) w.mem) := by
  obtain ⟨env, start, trace, pc, ready, mem⟩ := h.test size
  obtain ⟨stack, item, slots⟩ := h.headersAt
  have arr := h.1
  subst array
  have status : Verify.StatusSlot permissions live sp 0x6028 (headers 4) (regs 15) := by
    intro _
    exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
      kept (by decide), away (by decide), away (by decide), away (by decide)⟩
  have current : Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      regs start.mem := by
    rw [mem]
    exact env.reported (code := 2) status
  have head : Core.Output.Header start.mem (sp + 56) (headers 4) (headers 4 + 24)
      (headers 4 + 96) := by
    have gap : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
    rw [mem]
    exact stack.after fun i hi => (gap.field i 8 hi).read_store ..
  have empty : readLE start.mem (headers 4) 8 = 0 := by
    have gap : DisjointRead 0x4000 4 (headers 4) 8 := away (by decide)
    rw [mem, gap.read_store]
    exact item.1
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  obtain ⟨back, drop, before, w, steps, ret, last, link, restore, result, same⟩ :=
    Verify.finishNullItem (capacity := 4) (array := headers 4) (response := respond)
      current pc ready head first empty slots (releases _ _ _ _)
  rw [mem] at same
  refine ⟨start, back, trace, pc, drop, before, w, steps, ret, last, link, restore, result,
    ?_, same⟩
  have err : Span live 0x4000 4 := kept (by decide)
  rw [same.read err, readLE_store32]
  rfl

/-- After an early key failure, the verifier releases the original
array and returns false with error two. -/
theorem FalseEval.finish (h : FalseEval hash signature key ptr address array s out)
    (size : hash.length = 20) :
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4 [] out
      (fun w => w.pc = regs 1 ∧ GetOp.Restored regs w.regs ∧ w.regs 10 = 0 ∧
        (readLE w.mem 0x4000 4).truncate 32 = 2 ∧
        Keeps live (storeLE 4 out.mem 0x4000 2) w.mem) := by
  obtain ⟨_, result⟩ := h.output
  exact result.finish size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
