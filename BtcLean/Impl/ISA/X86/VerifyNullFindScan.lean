import BtcLean.Impl.ISA.X86.VerifyNullFindPrepared

/-!
  # The checked search starts at the actual OP_0 builder return

  Checked claims:
  * The checked prologue and nested reader scan the same two inline objects.
  * The complete scan reaches the zero count with a copy of the full locking program.
  * The setup and scan write only within their respective scratch regions.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The search starts at the real builder return and reaches the count test
after copying every token of the locking script. -/
structure NullFindScan (hash : List UInt8) (last s t : State) : Prop where
  /-- The checked helper entry and prologue lead to the copy loop. -/
  start : CheckedTrace permissions last s ∧
    NullFindLoop hash last.regs scriptCode scriptCode [] s
  /-- The setup writes only within the helper and reader scratch. -/
  frame : Scan.Framed last.mem s.mem findScratch 288
  /-- The scan and its nested shifts reach exhaustion. -/
  steps : FindSteps s t
  /-- Every read outside the two scratch areas survives the scan. -/
  reads : FindReads s.mem t.mem
  /-- The helper retained all 25 bytes and found no occurrence of OP_0. -/
  result : NullFindRead hash last.regs 25 0 (payToPubKeyHashScript hash) false t

/-- The builder's one-byte result determines the checked search and
the final zero count, including when the commitment contains zero bytes. -/
theorem NullBuiltPush.scan
    (b : NullBuiltPush flags hash key array origin start v done last)
    (size : hash.length = 20) :
    ∃ s t, NullFindScan hash last s t := by
  obtain ⟨first, after, measured⟩ := b.measure size
  obtain ⟨s, steps, frame, loop⟩ :=
    NullFindObjects.scan measured (b.objects.measured measured size) measured.saved size
  have init : NullFindLoop hash last.regs (lockAt 0) (lockAt (0 + 0)) [] s := loop
  obtain ⟨a, copy, test⟩ := init.interval (i := 0) (n := 0) size (by decide) (by decide)
  have walk : NullFindWalk hash last.regs 0 [] s a :=
    ⟨.single (.inr ⟨0, 0, 0, by decide, by decide, copy⟩), copy.reads (by decide), test⟩
  obtain ⟨t, path, reads, result⟩ := walk.complete size
  refine ⟨s, t, ⟨measured.call.trace.trans (measured.trace.trans steps), loop⟩,
    ?_, path, reads, result⟩
  intro a n gap
  exact (frame a n (gap.storeField 0 112 (by decide)) (gap.storeField 120 96 (by decide))).trans
    (measured.kept _ _ (gap.storeField 96 192 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
