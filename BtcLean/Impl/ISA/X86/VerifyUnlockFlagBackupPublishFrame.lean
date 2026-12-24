import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDigestMove
import BtcLean.Impl.ISA.X86.VerifyUnlockHashComplete

/-!
  # The verifier frame across digest publication

  The CHECKSIG input slots and the P2SH selector avoid both
  published end fields, the spill and the return address. The
  original saved array sits above the entire active stack pool.

  Checked claims:
  * Publication keeps all four CHECKSIG input slots and the caller flags.
  * The saved header and two saved data allocations remain intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {m out : Memory} {r : Nat → Word} {returned request alloc stub copied released after : State}
  {result ended : State}

/-- During publication the caller's live and saved regions may
change only at the link, spill and active occupied end. -/
def PublishedFrame (m out : Memory) : Prop :=
  ∀ a k, Span reserved a k → DisjointRead (sp - 8) 8 a k →
    DisjointRead (sp + 56#64) 8 a k → DisjointRead (sp + 1992#64) 8 a k →
    readLE out a k = readLE m a k

private theorem slotAway {a : Word} (h : Span reserved a n) :
    DisjointRead (Core.SequencePool.headers 4 + 48#64) 24 a n := by
  intro i hi
  by_contra! inside
  have loc := Core.SequencePool.region (pointer := Core.SequencePool.headers 4 + 48#64)
    (n := 24) (by decide) inside
  rcases h.2 i hi with orig | saved
  · exact (not_le_of_gt (lt_of_lt_of_le (lower _ orig) (by decide))) loc.1
  have lo := (Core.SequencePool.region (pointer := vector) (n := 4096) (by decide) saved).1
  exact (not_le_of_gt (lt_of_lt_of_le loc.2 (by decide))) lo

/-- The pop, replacement, concrete import response and final
release together preserve every unaffected caller read. The pop
may write its saved link and the occupied end only. -/
theorem publishedFrameAt {array fresh : Word} (slots : array = Core.SequencePool.headers 4)
    (drop : ∀ a k, DisjointRead (sp - 8) 8 a k → DisjointRead (sp + 1992#64) 8 a k →
      readLE returned.mem a k = readLE result.mem a k)
    (reuse : Recycled signature key ptr address array fresh returned request alloc)
    (transfer : AtTransfer array fresh alloc stub)
    (copy : Tokenizer.Keeps reserved stub.mem copied.mem)
    (release : Released signature key ptr address array fresh copied released after)
    (depth : DepthChecked after ended) : PublishedFrame result.mem ended.mem := by
  intro a k area link spill main
  have slot : DisjointRead (array + 48#64) 24 a k := slots.symm ▸ slotAway area
  rw [depth.2.2.1, release.readAt link spill main (slot.storeField 8 8 (by decide)),
    copy.read area, transfer.frame _ _ link slot, reuse.frame _ _ link slot,
    drop _ _ link main]

/-- Releasing the key copy keeps the reads required by publication. -/
theorem publishedFrame {array fresh : Word}
    (drop : Dropped signature key ptr address array fresh result returned)
    (reuse : Recycled signature key ptr address array fresh returned request alloc)
    (transfer : AtTransfer array fresh alloc stub)
    (copy : Tokenizer.Keeps reserved stub.mem copied.mem)
    (release : Released signature key ptr address array fresh copied released after)
    (depth : DepthChecked after ended) : PublishedFrame result.mem ended.mem :=
  publishedFrameAt drop.slots (fun _ _ => drop.readAt) reuse transfer copy release depth

/-- The signature checker, execution record, locking script
origin and complete flag word survive the publication writes. -/
theorem PublishedFrame.inputs (h : PublishedFrame m out)
    (slots : Eval.InputSlots m sp data (r 1) r) :
    Eval.InputSlots out sp data (r 1) r := by
  unfold PublishedFrame at h
  simp (disch := first | exact reserved.low (held (by decide)) |
    exact separate (by decide) (by decide) (by decide)) only [Eval.InputSlots, h]
  exact slots

/-- The verifier keeps its P2SH bit, conditional header and
both saved payloads through the hash replacement and release. -/
theorem PublishedFrame.saved (h : PublishedFrame m out)
    (saved : SavedCopy flags signature key m) :
    SavedCopy flags signature key out := by
  unfold PublishedFrame at h
  refine ⟨?_, ?_, fun bit => (saved.2.2 bit).preserve ?_⟩
  · rw [h _ _ (reserved.low (held (by decide)))]
    · exact saved.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := first | exact reserved.low (held (by decide)) |
      exact separate (by decide) (by decide) (by decide)) only [Output.Header, h]
    exact saved.2.1
  intro a k area gap
  apply h _ _ area
  all_goals exact gap _ _ (held (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
