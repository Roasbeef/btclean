import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopyReads

/-!
  # Releasing the RV64 HASH160 temporary

  The fresh payload belongs to the stack. The interpreter
  releases the original reader allocation at its own capacity.

  Checked claims:
  * The two end pointers advance before the linked sized delete.
  * The response returns to the actual jump into the stack check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

/-- The checked publication reaches sized delete with the
temporary digest, then returns and jumps to the stack check. -/
def Released (u t : State) : Prop :=
  ∃ call back, CheckedTrace permissions u call ∧ call.pc = coreRV64SizedDeleteBase ∧
    Text.Mapped call.pc coreRV64SizedDelete call.mem ∧
    TextAccess permissions call.pc coreRV64SizedDelete.size ∧
    call.regs 1 = coreRV64EvalScriptBase + 1992 ∧ call.regs 2 = child sp ∧
    (child sp).toNat % 16 = 0 ∧ call.regs 10 = reader 20 ∧ reader 20 ≠ 0 ∧
    call.regs 11 = 20 ∧ call.mem = published u.mem ∧
    respond call = some back ∧ back.pc = coreRV64EvalScriptBase + 1992 ∧
    CheckedTrace permissions back t ∧ t.pc = coreRV64EvalScriptBase + 460 ∧
    LoopRegs u.regs t.regs ∧ t.mem = published u.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every reached copy publishes the stack ends and releases
the actual twenty-byte reader allocation before the stack check. -/
theorem Copied.releaseFrom (run : Copied ptr address array fresh signature key out u)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : Hashed signature key ptr address array fresh out) :
    ∃ t, Released u t := by
  obtain ⟨loaded, ax⟩ :=
    origin.code size .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  obtain ⟨finish, cap⟩ := run.ends done
  obtain ⟨_, top, _, _, image, ex, _, _, stack⟩ := done
  have mapped := run.mapped (VerifySequenceFixture.kept (by decide +kernel))
    (away (by decide +kernel)) (away (by decide +kernel)) image
  have callee := run.mapped (VerifySequenceFixture.kept (by decide +kernel))
    (away (by decide +kernel)) (away (by decide +kernel)) loaded
  have arr := run.kept.1
  have write := stack.contents.2.2.2.1
  rw [arr] at write
  obtain ⟨_, _, _, _, _, _, _, pc, dst, slot, len, src, loop, _⟩ := run
  have s2 := (loop 2 (by decide)).trans top
  obtain ⟨call, path, target, link, arg, size, same, effect⟩ :=
    publishCall mapped ex s2 ((loop 9 (by decide)).trans origin.stack) dst slot len src
      write finish cap
  rw [← pc] at path
  obtain ⟨next, tail, check, regs, mem⟩ :=
    resumeAfterDelete (r := call.regs) (path.mapped mapped ex.2) ex
  rw [← link] at tail
  refine ⟨next, call, ⟨call.regs 1, call.regs, call.mem⟩, path, target, ?_, ?_, link,
    (same 2 (by decide)).trans s2, by decide, arg, by decide, size, effect,
    VerifySequencePool.atDelete target, link, tail, check, ?_, mem.trans effect⟩
  · rw [target]
    exact path.mapped callee ax.2
  · rw [target]
    exact ax
  rw [regs]
  exact same

/-- The original hash return releases its temporary and publishes the digest. -/
theorem Copied.release (run : Copied ptr address array fresh signature key out u)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : Hashed signature key ptr address array fresh out) :
    ∃ t, Released u t :=
  run.releaseFrom origin.history size done

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
