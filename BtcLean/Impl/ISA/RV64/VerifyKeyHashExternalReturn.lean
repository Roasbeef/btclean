import BtcLean.Impl.ISA.RV64.VerifyKeyHashExternalObject

/-!
  # The allocated RV64 signature builder return

  The old script, both input vectors and the original saved frame must
  survive growth just as they did on the inline return.

  Checked claims:
  * The external builder returns with the canonical script and original inputs.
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

open Core.SequencePool (reader signatureBuffer)
open VerifySequenceFixture (live kept)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)

variable {cap total : Nat} {keep : Word → Prop} {out : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A completed external copy returns to the original caller with the
full push and the exact allocated capacity, preserving the live inputs. -/
theorem ExternalPayload.returned {ctx : LoopFrame}
    (h : ExternalPayload b.regs ptr
    (Spend.signatureHeader signature).length signature.length w x z)
    (built : AtBuilder hash signature key ptr address array t b ctx)
    (head : AtHeader hash signature array b y u) (branch : AtCapacity signature ptr b u v)
    (growth : AtGrowth signature key ptr address array b v w)
    (long : 27 < signature.length) (bound : signature.length ≤ 520) :
    AtPush hash signature key ptr address array signatureBuffer t b z ∧
    readLE z.mem (pushObject + 8) 4 =
      word (Spend.signatureCapacity (Script.pushEncoding signature).length) := by
  obtain ⟨space, a, trace, mem, _, grown⟩ := growth
  have few := (headerWidth bound).2
  have big := (Spend.signatureGrowth bound).mpr long
  have limit := Spend.signatureTotal bound
  have small := (Spend.signatureCapacity_bounds big limit).2.1
  have room := bufferRoom long bound
  have fresh := space.allocate big limit
  have old : InlineHeader a.mem (Spend.signatureHeader signature) := by
    rw [mem, branch.mem]
    exact head.inlineBytes
  have reads := grown.reads (by omega)
  rw [mem, branch.mem] at reads
  have store := head.reads.store built.store
  have src := payloadInput (reads.store small fresh store) bound
  have fields := grown.fields few small
  obtain ⟨obj, capacity⟩ := h.object fields.2.1 fields.2.2 bound
  have script := h.script (grown.header old few) src bound
  have image := grown.mapped hash ((head.image.trace branch.trace).trace trace)
  obtain ⟨ready, written⟩ := h
  have frame : GrowthReads _ u.mem x.mem := ready.mem.symm ▸ reads
  have final := frame.written written room.le
  obtain ⟨saved, lengths⟩ := final.caller small (head.reads.saved built.saved)
    (head.reads.lengths built.lengths)
  refine ⟨⟨written.back.1.trans built.call.2, written.back.2, obj, script,
    final.locking small (head.reads.locking built.code), lengths, saved,
    final.store small fresh store, ?_⟩, capacity⟩
  obtain ⟨pre, out, run, _, last, rfl⟩ := written.path
  exact (ready.call.image image).trace (run.tail last)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
