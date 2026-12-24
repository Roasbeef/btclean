import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry

/-!
  # The frame of the signature builder and deletion routine

  The caller owns its saved registers and vector headers throughout.
  The separate allocation is bounded by the maximum growth capacity.

  Checked claims:
  * Inline and allocated patterns preserve the caller outside two regions.
  * The builder and cleanup preserve gp and tp.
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

open Core.SequencePool (signatureBuffer)

/-- The nested calls may use their common stack area and the single
temporary pattern allocation. The Boolean output has not yet been written. -/
def HelperReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead deleteScratch 576 a k → DisjointRead signatureBuffer 784 a k →
    readLE heap a k = readLE m a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder confines changes to its stack and temporary buffer on
both the inline and external paths. It preserves gp and tp in either case. -/
theorem BuiltPush.preserved {ctx : LoopFrame} {data : Word} {out : State}
    (h : BuiltPush hash signature key ptr address array data s t b out ctx)
    (bound : signature.length ≤ 520) :
    HelperReads t.mem out.mem ∧ GlobalRegs t.regs out.regs := by
  refine ⟨?_, GlobalRegs.trans h.built.globals (GlobalRegs.of_restored h.pushed.regs.1)⟩
  obtain ⟨z, y, u, v, _, _, head, branch, body⟩ := h.path
  have inline : (keyHashScript hash).length ≤ 28 := by simp [keyHashScript, h.size]
  intro a k frame buf
  have obj : DisjointRead pushObject 32 a k := frame.storeField 424 32 (by decide)
  have prefixRead : readLE u.mem a k = readLE t.mem a k :=
    (head.reads a k (frame.storeField 144 192 (by decide)) obj).trans
      (h.built.frame a k (frame.storeField 336 240 (by decide))
        (fun large => absurd inline (by omega)))
  apply Eq.trans _ prefixRead
  rcases body with ⟨short, _, direct⟩ | ⟨long, _, _, w, back, growth, ready, written⟩
  · exact (direct.frame short a k obj).trans (by rw [branch.mem])
  obtain ⟨_, p, _, mem, _, grown⟩ := growth
  have room := bufferRoom long bound
  have reads := grown.reads (by omega)
  rw [mem, branch.mem] at reads
  have small := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth bound).mpr long)
    (Spend.signatureTotal bound)).2.1
  have grownFrame : GrowthReads _ u.mem back.mem := ready.mem.symm ▸ reads
  have buffer : DisjointRead signatureBuffer
      (Spend.signatureCapacity (pushEncoding signature).length) a k := by
    simpa using buf.storeField 0 (Spend.signatureCapacity (pushEncoding signature).length)
      (by omega)
  exact grownFrame.written written room.le a k (frame.storeField 144 64 (by decide)) obj buffer

/-- Cleanup preserves the caller's fixed registers and all its reads
outside the helper area, regardless of the signature's allocation path. -/
theorem AtEncoding.preserved {ctx : LoopFrame}
    (h : AtEncoding hash signature key ptr address array s t u ctx)
    (bound : signature.length ≤ 520) :
    VectorAtSigCall hash signature key ptr address array s t ctx ∧
    HelperReads t.mem u.mem ∧ GlobalRegs t.regs u.regs := by
  obtain ⟨data, b, out, a, back, push, call, del, clean⟩ := h.path
  obtain ⟨reads, fixed⟩ := push.preserved bound
  refine ⟨push.call, ?_, ((fixed.trans call.globals).trans
    (GlobalRegs.of_restored del.restored)).trans clean.globals⟩
  intro p k frame buf
  rw [clean.mem, del.output.frame _ _ (frame.storeField 0 336 (by decide))
    (frame.storeField 392 32 (by decide)), call.mem]
  exact reads p k frame buf

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
