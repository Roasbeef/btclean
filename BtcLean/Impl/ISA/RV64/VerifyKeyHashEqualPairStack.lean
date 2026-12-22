import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualRemoved

/-!
  # The live RV64 stack after EQUALVERIFY drops both inputs

  The payload allocation and the twenty-byte reader remain separate.
  The four-slot header now describes only the two unlocking items.

  Checked claims:
  * The original unlocking signature and key survive both delete returns.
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

/-- After the two deletes, the original unlocking pair is the
whole active stack. Core still has the decision and the reader
points at the final CHECKSIG opcode. -/
def AfterPair (hash signature key : List UInt8) (ptr address array : Word) (t : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  t.pc = coreRV64EvalScriptBase + 6270 ∧
  t.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) ∧
  t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  readLE t.mem (child sp + 204) 4 = 136 ∧
  Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  Active hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) t ctx

/-- The two releases change only the caller's stack end. The
caller retains both original payloads and the reusable reader. -/
theorem PairRemoved.afterWith {ctx : LoopFrame} (run : PairRemoved array s t)
    (seen : Compared hash signature key ptr address array s ctx)
    (preserve : ∀ r, ctx.caller r s.mem → ctx.caller r t.mem) :
    AfterPair hash signature key ptr address array t ctx := by
  obtain ⟨⟨u, first, second⟩, pc, bit, regs, mem⟩ := run
  obtain ⟨_, matchBit, _, _, inv, code, empty, state⟩ := seen
  have image := second.image (first.image state.image)
  have gap : DisjointRead (sp + 64) 8 (child sp) 1744 := away (by decide)
  have frame : Framed s.mem t.mem (sp + 64) 8 := mem.symm ▸ poppedFrame
  have readerGap := gap.field 312 24 (by decide)
  have ready : Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) :=
    empty.after fun i hi => frame _ _ (readerGap.field i 8 hi)
  have preserved := state.preserved (t := ⟨t.pc, t.regs, s.mem⟩) rfl regs.1
  obtain ⟨r, dst, obj, caller, loop⟩ := preserved.caller
  refine ⟨pc, bit.trans matchBit, regs.2.trans inv,
    (frame _ _ (gap.field 204 4 (by decide))).trans code, ready,
    image, state.control.after (fun i hi _ => frame _ _ (gap.field i 8 (by omega))),
    preserved.baseVersion, ⟨r, dst, obj, preserve r caller, loop⟩,
    (frame _ _ (gap.field 208 8 (by decide))).trans state.current,
    ⟨_, ready⟩, ?_⟩
  let rest := [(payload 2, Hash160.hash160 key), (payload 3, hash)]
  refine Eval.Payload.Sequence.Store.pop (rest := rest) state.store (by simp) ?_ ?_
  · rw [mem]
    exact state.store.header.setFinish (array + 48)
  exact fun _ _ _ awayFromLive => frame _ _ (awayFromLive _ _ (ctx.span (by decide)))

/-- The clear-flag caller's frame excludes the active stack end. -/
theorem PairRemoved.after (run : PairRemoved array s t)
    (seen : Compared hash signature key ptr address array s) :
    AfterPair hash signature key ptr address array t :=
  run.afterWith seen fun _ caller => caller.change fun a fit low apart =>
    (show Framed s.mem t.mem (sp + 64) 8 from run.2.2.2.2.symm ▸ poppedFrame)
      a 8 (callerAway fit low apart (by decide))

omit supplied in
/-- Both deletes leave the private allocator index unchanged. -/
theorem PairRemoved.index (run : PairRemoved array s t) :
    VerifySequencePool.index t.mem = VerifySequencePool.index s.mem := by
  obtain ⟨_, first, second⟩ := run.1
  exact second.index.trans first.index

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
