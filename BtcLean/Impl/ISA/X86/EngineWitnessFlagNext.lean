import BtcLean.Impl.ISA.X86.EngineWitnessFlagHashBack

/-!
  # The x86-64 tokenizer after HASH160 with consensus flags

  The original dispatch advanced the tokenizer to the commitment
  push. The later calls change the stack depth while preserving
  the cursor and the live transaction header.

  Checked claims:
  * The hash return preserves the dispatcher's engine outside the depth field.
  * The next Step has the tokenizer and permissions for the commitment.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z : State} {flags : Script.Flags}

/-- The actual flagged dispatch determines every non-depth engine
read at the Step continuation after all three linked returns. -/
theorem ReturnedHash.origin (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    HashOriginWith m i (btcdFlagArgument flags) sig hash z.mem := by
  obtain ⟨t, _, _, _, entered, sha⟩ := run.start.path
  obtain ⟨v, w, _, _, check, _, call⟩ := entered.dispatch.call
  have before := entered.call.upper.trans sha.upper
  refine ⟨s, t, v, w, built, check, ?_⟩
  intro off n fits excluded
  have depth : DisjointRead (window 0 + 296) 8 (window 0 + off) n :=
    DisjointRead.atOffsets _ excluded
  have slot : DisjointRead (StackPush.slot (window 2) 2) 24 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have inRange : RV64.Span (prior 4) (window 0) 440 := priorSpan (by decide)
  have scratch : DisjointRead 0x7000 hashScratch (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have saved := call.engine off.toNat n fits
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at saved
  have data : RV64.Span (prior 4) (window 0 + off) n :=
    by simpa using inRange.field off.toNat n fits
  have area : DisjointRead 0x7000 hashScratch (window 0 + off) n :=
    by simpa using scratch.field off.toNat n fits
  exact (run.held _ _ data area depth (by simpa using slot.field off.toNat n fits)).trans
    ((before _ _ data area).trans
      ((entered.request.keep (by simpa using frameApart.field off.toNat n fits) depth).trans saved))

/-- The constructor supplies the real access windows. The checked
handler preserves the next locking cursor at byte two. -/
theorem ReturnedHash.context (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript hash)) :
    NextLock z.mem (Script.payToPubKeyHashScript hash) :=
  (run.origin built).restore run.stack.kept (DigestLayout.setupIn ok)
    (DigestLayout.executeCodeIn ok) (DigestLayout.parserIn ok) ctx

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
