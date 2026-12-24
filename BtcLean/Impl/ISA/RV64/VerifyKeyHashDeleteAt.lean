import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualDigest

/-!
  # Loaded sized deletes in RV64 Core

  The same pool connection handles the commitment, digest and
  later nonempty Boolean. Every request uses an aligned return link.

  Checked claims:
  * Every request at this entry receives a response with unchanged memory.
  * The static image and the private allocation index survive the call.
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

/-- Core calls a loaded sized delete on a nonnull allocation with
the supplied capacity. The pool returns to the checked link without
writing memory or disturbing the active interpreter registers. -/
def DeleteAt (buf : Word) (length : Nat) (link : Word) (s t : State) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ call.pc = coreRV64SizedDeleteBase ∧
    Text.Mapped call.pc coreRV64SizedDelete call.mem ∧
    TextAccess permissions call.pc coreRV64SizedDelete.size ∧
    call.regs 1 = link ∧ link &&& ~~~1 = link ∧ call.regs 2 = child sp ∧
    (child sp).toNat % 16 = 0 ∧ call.regs 10 = buf ∧ buf ≠ 0 ∧
    call.regs 11 = word length ∧ respond call = some t ∧
    t = ⟨call.regs 1, call.regs, call.mem⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A reached delete request with the original mapped entry
receives a finite response on the common pool. -/
theorem ScriptImage.deleteAt {script : List UInt8} {buf link : Word} {length : Nat}
    (h : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (path : CheckedTrace permissions s t) (pc : t.pc = coreRV64SizedDeleteBase)
    (ret : t.regs 1 = link) (even : link &&& ~~~1 = link)
    (top : t.regs 2 = child sp) (arg : t.regs 10 = buf) (nz : buf ≠ 0)
    (cap : t.regs 11 = word length) :
    DeleteAt buf length link s ⟨t.regs 1, t.regs, t.mem⟩ := by
  refine ⟨t, path, pc, ?_, ?_, ret, even, top, by decide, arg, nz, cap,
    VerifySequencePool.atDelete pc, rfl⟩
  · rw [pc]
    exact (h.trace path).mapped size (imageIndex coreRV64SizedDeleteBase) rfl (by decide)
  rw [pc]
  exact executable .delete (by decide)

/-- A delete return retains the entire static image. -/
theorem DeleteAt.image {script : List UInt8} {buf link : Word} {length : Nat}
    (h : DeleteAt buf length link s t) (before : ScriptImage script s.mem) :
    ScriptImage script t.mem := by
  obtain ⟨call, path, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact before.trace (t := call) path

omit supplied in
/-- Deleting an operand does not change the private allocator index. -/
theorem DeleteAt.index {buf link : Word} {length : Nat}
    (h : DeleteAt buf length link s t) :
    VerifySequencePool.index t.mem = VerifySequencePool.index s.mem := by
  obtain ⟨call, path, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact VerifySequencePool.unchanged (t := call) path

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
