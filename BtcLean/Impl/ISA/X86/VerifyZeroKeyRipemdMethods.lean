import BtcLean.Impl.ISA.X86.VerifyZeroKeyRipemd
import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdFinished

/-!
  # The linked RIPEMD calls above an empty key

  The constructor and writer supply the existing hash service entries.
  The client keeps the output buffer separate from its occupied slots.

  Checked claims:
  * The linked write consumes the SHA output and finalize writes the key hash.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open Eval.Hash (invokeRipemdWrite ripemdWriteCode_eq invokeRipemdFinish ripemdFinishCode_eq)

variable {array fresh : Word} {back call reply ripemd fin result : State} {scratch : Memory}

/-- The instructions following the constructor RET establish all
preconditions of the single-block RIPEMD Write service. -/
theorem writeZeroKeyDigest (h : RipemdReady [] ripemd back)
    (live : ZeroKeyLive hash signature array ripemd.mem) :
    ∃ call, RipemdWriting [] ripemd back call := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (h.effects.image live.code) 9631 16
  have exec := region_span ex (by decide +kernel : 9631 + 16 ≤ coreAMD64EvalScript.size)
  rw [← ripemdWriteCode_eq] at code exec
  have run := invokeRipemdWrite (r := back.regs) (f := back.flags) (fs := back.fsBase)
    code exec h.regs.1 (writable (by decide) (by decide)) (by decide)
  rw [← show back.pc = coreAMD64EvalScriptBase + 9631#64 + 0 from h.pc] at run
  obtain ⟨_, c, path, target, tls, top, obj, src, len, bp, script, buf, mid, df, mem⟩ := run
  have pc : c.pc = coreAMD64Ripemd160WriteBase := target
  have effects : RipemdEffects ripemd.mem c.mem := by rw [mem]; exact h.effects.push _
  have clear : c.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact h.saved.2
  have slot : readLE c.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9647 := by
    rw [mem]
    exact Scan.read_eight ..
  have frame : Framed back.mem c.mem (sp - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨c, path, pc, ?_, libraryEntry top clear slot (by decide), obj.trans h.receiver,
    ⟨src.trans h.buffers.2, len⟩, ⟨tls.trans h.regs.2.2, bp.trans h.regs.2.1,
      script.trans h.saved.1, buf.trans h.buffers.1, mid.trans src.symm⟩, ?_, ?_, ?_,
    ?_, ?_, effects⟩
  · rw [pc]
    exact ⟨(effects.images live.text).ripemdWrite, executable (by decide) (by decide +kernel)⟩
  · rw [obj, h.receiver]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [obj, src, h.receiver, h.buffers.2]
    exact ⟨readable (by decide), separate (by decide) (by decide) (by decide)⟩
  · rw [top, obj, src, h.receiver, h.buffers.2]
    constructor <;> exact separate (by decide) (by decide) (by decide)
  · rw [obj]
    apply h.init.after frame
    rw [h.receiver]
    exact separate (by decide) (by decide) (by decide)
  rw [src]
  apply h.digest.after frame
  rw [h.buffers.2]
  exact separate (by decide) (by decide) (by decide)

/-- The checked method call consumes Write's actual return value and
the destination retained by R13. -/
theorem finishZeroKeyDigest (h : RipemdWritten [] scratch ripemd call reply)
    (prior : RipemdWriting [] ripemd back call)
    (live : ZeroKeyLive hash signature array ripemd.mem) :
    ∃ fin, RipemdFinishing [] ripemd reply fin := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have fx := h.effects prior.effects
  have code := region_mapped (fx.image live.code) 9647 11
  have exec := region_span ex (by decide +kernel : 9647 + 11 ≤ coreAMD64EvalScript.size)
  rw [← ripemdFinishCode_eq] at code exec
  have run := invokeRipemdFinish (r := reply.regs) (f := reply.flags) (fs := reply.fsBase)
    code exec h.top.1 (writable (by decide) (by decide)) (by decide)
  rw [← show reply.pc = coreAMD64EvalScriptBase + 9647#64 + 0 from h.pc] at run
  obtain ⟨_, f, path, target, tls, top, obj, dst, bp, script, buf, mid, df, mem⟩ := run
  have pc : f.pc = coreAMD64Ripemd160FinalizeBase := target
  have effects : RipemdEffects ripemd.mem f.mem := by rw [mem]; exact fx.push _
  have clear : f.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact h.top.2
  have slot : readLE f.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9658 := by
    rw [mem]
    exact Scan.read_eight ..
  obtain ⟨fs, saved, idx, dest, src⟩ := h.saved
  refine ⟨f, path, pc, ?_, libraryEntry top clear slot (by decide),
    ⟨obj, obj.trans h.receiver.2⟩, dst.trans dest,
    ⟨tls.trans fs, bp.trans saved, script.trans idx, buf.trans dst.symm,
      mid.trans src⟩, ?_, ?_, ?_, ?_, effects⟩
  · rw [pc]
    exact ⟨(effects.images live.text).ripemdFinish, executable (by decide) (by decide +kernel)⟩
  · rw [obj, h.receiver.2]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [obj, h.receiver.2, dst, dest]
    exact ⟨digestWritable, separate (by decide) (by decide) (by decide)⟩
  · rw [top, obj, h.receiver.2, dst, dest]
    constructor <;> exact separate (by decide) (by decide) (by decide)
  rw [obj, mem]
  apply h.data.after (base := sp - 8) (n := 8) (fun _ _ gap => gap.read_store _ _)
  rw [h.receiver.2]
  exact separate (by decide) (by decide) (by decide)

/-- The header points to exactly the allocation whose twenty bytes
were set by the service. -/
theorem zeroKeyDigestHolds (h : RipemdFinished [] scratch ripemd fin result)
    (live : ZeroKeyLive hash signature array ripemd.mem) :
    Core.Output.Holds result.mem (sp + 960#64) (reader 20) (reader 20 + 20)
      (Hash160.hash160 []) := by
  refine ⟨?_, h.digest⟩
  rw [Hash160.hash160_length, show word 20 = 20 from rfl]
  apply live.result.after
  intro i hi
  apply h.effects
  all_goals
    refine DisjointRead.field (base := sp + 960#64) (n := 24) ?_ i 8 hi
    exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
