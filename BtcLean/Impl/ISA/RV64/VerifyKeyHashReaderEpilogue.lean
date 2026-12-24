import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionFrame
import BtcLean.Impl.ISA.RV64.EvalPayloadRelease

/-!
  # Returning through the RV64 interpreter’s reader cleanup

  A released reader has zero or more active bytes and twenty bytes
  of capacity. The destructor passes its capacity to sized delete.

  Checked claims:
  * The reached call passes the actual reader allocation to sized delete.
  * The epilogue checks the guard, restores the registers and returns s0.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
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

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Cleanup releases the reader's allocation and checks the guard. The
interpreter restores its caller, returns the saved verdict and leaves the status untouched. -/
theorem releaseReaderFrom {finish buf : Word} {q : Nat → Word} {script : List UInt8}
    {cap : Nat} (nz : buf ≠ 0)
    (call : ∃ u, Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 q 328 (q 11) 344 u ∧
      u.regs = r)
    (inner : ∃ saved, Eval.Saved saved (child sp) 0xc0ffee r ∧
      Verify.Keeps (child sp) 1624 1744 saved s.mem)
    (cell : readLE s.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028)
    (key : readLE s.mem 0x6028 8 = 0xc0ffee)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64EvalScriptBase + 538) (top : s.regs 2 = child sp)
    (gp : s.regs 3 = r 3) (tp : s.regs 4 = r 4)
    (first : s.regs 26 = 0) (last : s.regs 25 = 0)
    (vec : Core.Output.Header s.mem (child sp + 312) buf finish (buf + word cap)) :
    ∃ back, DeleteAt buf cap (coreRV64EvalScriptBase + 606) s back ∧
      Returns permissions back (fun u =>
        u.pc = r 1 ∧ GetOp.Restored r u.regs ∧ u.regs 10 = s.regs 8 ∧ u.mem = s.mem) := by
  obtain ⟨u, args, rfl⟩ := call
  obtain ⟨_, link, _, _, _, _, _, _, _, _, live⟩ := args
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨code, exec⟩ := Eval.executableWindow (code := Eval.body) (off := 0) (len := 1408)
    mapped ex rfl (by decide) (by decide) (by decide +kernel)
  change Text.Mapped coreRV64EvalScriptBase Eval.body s.mem at code
  change TextAccess permissions coreRV64EvalScriptBase Eval.body.size at exec
  obtain ⟨call, path, target, ra, base, global, thread, bit, ptr, cap', mem⟩ :=
    Eval.Payload.release (n := cap) code (readable (by decide)) (by decide)
      top first last vec.1 nz vec.2.2 exec
  rw [← pc] at path
  have free := image.deleteAt (length := cap) size path target ra (by decide)
    base ptr nz cap'
  obtain ⟨saved, before, same⟩ := inner
  have stack : u.regs 2 = child sp + 1744 := live.1
  have even : u.regs 1 &&& ~~~1 = u.regs 1 := by rw [link]; decide
  have restored := Eval.retireAfter code (readable (by decide)) (by decide)
    stack even (access (by decide)) cell (access (by decide)) key
    before same base (global.trans gp) (thread.trans tp) exec
  rw [← ra, bit] at restored
  refine ⟨_, free, ?_⟩
  rw [mem]
  exact restored

/-- The original clear-flag caller discharges all four return obligations. -/
theorem Caller.releaseReader {finish : Word}
    (caller : Caller r s.mem) (image : ImageAt hash s.mem) (size : hash.length = 20)
    (pc : s.pc = coreRV64EvalScriptBase + 538) (top : s.regs 2 = child sp)
    (gp : s.regs 3 = r 3) (tp : s.regs 4 = r 4)
    (first : s.regs 26 = 0) (last : s.regs 25 = 0)
    (vec : Core.Output.Header s.mem (child sp + 312) (reader 20) finish (reader 20 + 20)) :
    ∃ back, DeleteAt (reader 20) 20 (coreRV64EvalScriptBase + 606) s back ∧
      Returns permissions back (fun u =>
        u.pc = r 1 ∧ GetOp.Restored r u.regs ∧ u.regs 10 = s.regs 8 ∧ u.mem = s.mem) :=
  releaseReaderFrom (cap := 20) (by decide) caller.call caller.inner caller.cell caller.key image
    size pc
    top gp tp first last vec

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
