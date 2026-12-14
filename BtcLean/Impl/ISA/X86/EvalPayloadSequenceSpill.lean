import BtcLean.Impl.ISA.X86.EvalPayloadSequenceStack

/-!
  # The two allocator spills below the in-place append

  With room in the outer vector the interpreter calls operator new
  directly. Its two scratch words occupy [sp - 24, sp - 8). The link
  at sp - 8 remains live. Even while those words are dead, the allocator
  must return storage separate from the entire reusable helper frame.

  Checked claims:
  * All bytes outside those two words retain their original protection.
  * The returned pointer is fresh for later calls with the whole frame.
  * The interpreter can use its existing checked spare-capacity path.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

variable {program : List UInt8} {h : Mark} {dest : Word}

/-- Only the two words below the link may be overwritten during this call. -/
def spareKept (live : Word → Prop) (sp x : Word) : Prop :=
  live x ∧ 16 ≤ (x - (sp - 24)).toNat

/-- The scratch words lie inside the next helper call's reserved space. -/
theorem scratchAt (depth : sp = low + 136) :
    sp - 24 = low + 16 + 96#64 := by
  rw [depth, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- Outside the two spills the allocator preserves every live span. -/
theorem keepSpan (span : Span live a n) (away : DisjointRead (sp - 24) 16 a n) :
    Span (spareKept live sp) a n :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, away i hi⟩⟩

/-- Fresh storage returned by the in-place allocator must also avoid
the two reserved words that it was allowed to overwrite. -/
def SpillRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp array : Word) (count n : Nat) (s : State) : Prop :=
  SpareRuntime p (spareKept live sp) response bias fn sp array count n s.mem s ∧
    ∀ ptr mid, Numeric.ViaNew p (spareLive (spareKept live sp) array count) response
      (bias + coreAMD64OperatorNewBase) (spareBase bias + 730) (sp - 8) (word n) ptr s mid →
      DisjointRead (sp - 24) 16 ptr n

/-- Both the array and the next helper frame remain disjoint from the
new payload after the checked operator new call. -/
theorem SpillRuntime.fresh
    (runtime : SpillRuntime p live response bias fn sp array count n s)
    (calls : SpareCalls p (spareLive (spareKept live sp) array count) response
      bias fn sp buf ptr n s t)
    (data : DataAllocation (spareLive (spareKept live sp) array count) p ptr n) :
    DataAllocation (spareLive live array count) p ptr n := by
  obtain ⟨mid, path, _⟩ := calls
  refine StackItems.restrictFresh (StackItems.extendFresh data (runtime.2 ptr mid path)) ?_
  intro a ha
  rcases ha with live | slot
  · rcases lt_or_ge (a - (sp - 24)).toNat 16 with inside | outside
    · exact .inr inside
    exact .inl (.inl ⟨live, outside⟩)
  exact .inl (.inr slot)

/-- The two spill words miss the link, frame, reader, script interpreter
and main stack object required for in-place publication. -/
theorem spareInputs
    (layout : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (depth : sp = low + 136)
    (write : UserSpan p.writable (low + 16) 120)
    (outer : DisjointRead low 136 stack 24)
    (source : DisjointRead (low + 16) 120 buf cap) :
    SpareInputs p (spareKept live sp) m bias sp stack array buf d count cap bytes := by
  refine ⟨layout.image, layout.exec, keepSpan layout.text ?_, layout.alloc, layout.newExec,
    ⟨layout.frame.1, layout.frame.2.1, keepSpan layout.frame.2.2 ?_⟩,
    ⟨layout.link.1, layout.link.2.1, keepSpan layout.link.2.2.1 ?_, layout.link.2.2.2⟩,
    ⟨layout.object.1, layout.object.2.1, keepSpan layout.object.2.2.1 ?_, layout.object.2.2.2⟩,
    layout.arg, layout.minimal, layout.alt, layout.head,
    StackItems.restrictFresh layout.storage (fun _ h => h.1), layout.depth, layout.room,
    layout.reader, layout.size,
    ⟨layout.source.1, keepSpan layout.source.2.1 ?_, layout.source.2.2⟩⟩
  · rw [scratchAt depth]
    exact (textAway write layout.exec).storeField 96 16 (by decide)
  · rw [scratchAt depth, BitVec.add_assoc]
    have frame := ((above depth).storeField 112 16 (by decide)).field 0 1848 (by decide)
    rw [BitVec.add_zero] at frame
    exact frame
  · rw [scratchAt depth, linkAt depth]
    exact DisjointRead.atOffsets (low + 16) (by decide)
  · rw [scratchAt depth, BitVec.add_assoc]
    exact outer.storeField 112 16 (by decide)
  rw [scratchAt depth]
  exact source.storeField 96 16 (by decide)

/-- Owned payloads cannot intersect the two live helper words, so one
can protect the payload list before or after dropping the spills. -/
theorem keepItems {readable writable : Word → Prop}
    (owned : Owned live readable writable items)
    (slots : Span live (sp - 24) 16) :
    spareKept (withItems live items) sp = withItems (spareKept live sp) items := by
  funext x
  apply propext
  constructor
  · rintro ⟨base | item, away⟩
    · exact .inl ⟨base, away⟩
    exact .inr item
  rintro (⟨base, away⟩ | ⟨⟨ptr, bytes⟩, member, ix⟩)
  · exact ⟨.inl base, away⟩
  refine ⟨.inr ⟨_, member, ix⟩, ?_⟩
  have gap := (owned.fresh member).apart slots
  have atByte := gap.flip (x - ptr).toNat ix
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm ptr, BitVec.sub_add_cancel] at atByte
  exact atByte

/-- A preserved span of caller data does not need the stack payloads
to prove its continued protection. -/
theorem keepCaller (span : Span live a n)
    (safe : Span (spareKept (withItems live items) sp) a n) :
    Span (spareKept live sp) a n :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, (safe.2 i hi).2⟩⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
