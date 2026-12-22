import BtcLean.Impl.ISA.X86.VerifyNullFindScan

/-!
  # FindAndDelete returns zero to the empty-signature caller

  Checked claims:
  * The exhausted scan takes the checked no-match path and returns to the caller.
  * The original script and its direct length survive, with writes confined to scratch.
  * The builder return suffices to derive the scan, write bound and return value.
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

/-- The same execution scans the program, takes the zero-count branch
and returns with the original locking script and a zero deletion count. -/
structure NullFindReturn (hash : List UInt8) (last s t final out : State) : Prop where
  /-- The actual builder return reaches the exhausted count test. -/
  scan : NullFindScan hash last s t
  /-- The no-match branch leaves all memory unchanged. -/
  publication : CheckedTrace permissions t final ∧ final.mem = t.mem
  /-- All writes stay inside the helper and reader scratch. -/
  frame : Scan.Framed last.mem out.mem findScratch 288
  /-- The direct length of the surviving program is 25. -/
  count : readLE out.mem (scriptCode + 28) 4 = word 25
  /-- The checked return reports the retained bytes and zero deletions. -/
  result : FindReturned last.regs (payToPubKeyHashScript hash) 0 final out

variable {final : State}

/-- With a zero count, even the copy of the locking script remains
outside the region that the helper may change. -/
theorem NullFindReturn.writes (h : NullFindReturn hash last s t final out) :
    FindWrites last.mem out.mem :=
  fun a n gap _ => h.frame a n gap

/-- Starting at the actual OP_0 builder return, the helper returns zero
without modifying the inline locking script or its count. -/
theorem NullBuiltPush.findReturn
    (b : NullBuiltPush flags hash key array origin start v done last)
    (size : hash.length = 20) :
    ∃ s t final out, NullFindReturn hash last s t final out := by
  obtain ⟨s, t, scan⟩ := b.scan size
  obtain ⟨final, path, mem, prepared⟩ := scan.result.noChange size
  obtain ⟨out, returned⟩ := prepared.finish (Spend.keyHashLength size).le (by decide)
  refine ⟨s, t, final, out, scan, ⟨path, mem⟩, ?_, ?_, returned⟩
  · intro a n gap
    rw [returned.mem, mem, scan.reads a n (gap.storeField 0 112 (by decide))
      (gap.storeField 120 96 (by decide)), scan.frame a n gap]
  rw [returned.mem, prepared.length, Spend.keyHashLength size]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
