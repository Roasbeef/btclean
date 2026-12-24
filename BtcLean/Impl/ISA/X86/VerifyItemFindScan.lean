import BtcLean.Impl.ISA.X86.VerifyItemFindMeasure
import BtcLean.Impl.ISA.X86.VerifyUnlockFindScanned
import BtcLean.Impl.ISA.X86.VerifySavedPairFindScan

/-!
  # Scanning all 25 locking bytes on the actual flagged caller with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The original call reaches the first comparison through its actual frame.
  * The exhausted count and bytes agree with Script.findAndDelete.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Deletion

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags} {begin finish : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked scan starts from the real builder return, visits
all token boundaries and publishes the independent byte and count result. -/
structure ItemFindScan (hash signature key : List UInt8) (ptr address array buffer : Word)
    (last s t : State) : Prop where
  /-- The caller holds the canonical signature push and locking script. -/
  built : ∃ call builder fin,
    ItemBuiltPush hash signature key ptr address array buffer call builder fin last
  /-- The checked helper entry and prologue lead to the copy loop. -/
  start : CheckedTrace permissions last s ∧
    FindLoop hash signature buffer last.regs scriptCode scriptCode [] 0 s
  /-- The setup writes only the helper and reader scratch. -/
  frame : Scan.Framed last.mem s.mem findScratch 288
  /-- The checked scan and its called shifts reach exhaustion. -/
  steps : FindSteps s t
  /-- Every read outside the two scratch areas survives the scan. -/
  reads : FindReads s.mem t.mem
  /-- The final count and bytes are the independent deletion result. -/
  result : FindRead hash signature buffer last.regs 25 0
    (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature))
    (Spend.keyHashMatches hash signature).length false t

/-- Starting with the built push and its measured storage executes
the linked token walk through the checked deletion count test. -/
theorem ItemBuiltPush.scan
    (b : ItemBuiltPush hash signature key ptr address array buffer v u done last)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ s t, ItemFindScan hash signature key ptr address array buffer last s t := by
  obtain ⟨first, after, measured⟩ := b.measure size limit
  obtain ⟨s, steps, frame, loop⟩ :=
    measured.scan (measured.inputs (b.objects limit) size) measured.saved size
  have init : FindLoop hash signature buffer last.regs (lockAt 0) (lockAt (0 + 0)) [] 0 s :=
    loop
  obtain ⟨a, copy, test⟩ := init.interval (i := 0) (n := 0) size (by decide) (by decide)
  have walk : FindWalk hash signature buffer last.regs 0 [] 0 s a :=
    ⟨.single (.inr ⟨0, 0, 0, by decide, by decide, copy⟩), copy.reads (by decide), test⟩
  obtain ⟨t, path, reads, result⟩ := walk.complete size limit
  refine ⟨s, t, ⟨v, u, done, b⟩, ⟨measured.call.trace.trans
    (measured.trace.trans steps), loop⟩, ?_, path, reads, result⟩
  intro a n gap
  exact (frame a n (gap.storeField 0 112 (by decide)) (gap.storeField 120 96 (by decide))).trans
    (measured.kept _ _ (gap.storeField 96 192 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
