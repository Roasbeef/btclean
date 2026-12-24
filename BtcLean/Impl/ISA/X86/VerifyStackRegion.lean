import BtcLean.Impl.ISA.X86.VerifyStackLock
import BtcLean.Impl.ISA.X86.EvalSplitPoint
import BtcLean.Impl.ISA.X86.VerifySequencePoolAdd

/-!
  # The saved stack during the x86-64 locking interpreter

  The locking interpreter may not write to the verifier's copy of the stack.
  The copy lives between the largest header array and the first reader
  buffer, so the pool gives every answer that it would give without it.

  Checked claims:
  * The whole region of the copy is separate from the active stack.
  * The pool supplies the reader and the next insertion beside the copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (regionSize)
open Core.SequencePool (headers headers_nat Earlier Reserved reader)
open StackItems (Items withItems withRegion)
open VerifyWitness (low)
open Eval.Payload (withBuffer)
open Eval.Payload.Sequence (inserting AddRuntime)

variable {m : Memory} {items : Items} {s : State} {count n cap : Nat} {stack x : Word}

/-- The locking interpreter protects the caller's bytes and the region that
holds the verifier's copy. -/
def lockLive : Word → Prop := withRegion live backup regionSize

/-- Everything protected by the unlocking call is still protected. -/
theorem moreLive (x : Word) (h : live x) : lockLive x := .inl h

/-- The region lies above every header array and below every reader buffer. -/
theorem region_range (h : (x - backup).toNat < regionSize) :
    0x4300000 ≤ x.toNat ∧ x.toNat < 0x4400000 := by
  have bounds := Core.SequencePool.region (by decide : backup.toNat + regionSize ≤ 2 ^ 64) h
  change 0x4300000 ≤ x.toNat ∧ x.toNat < 0x4300000 + 0x90000 at bounds
  omega

/-- No header array meets the region. -/
theorem region_headers (bound : count ≤ 2000) :
    DisjointRead backup regionSize (headers count) (24 * count) := by
  have addr := headers_nat bound
  apply separate (by decide) (by omega)
  right
  change _ ≤ 0x4300000
  omega

/-- The region is separate from the caller's data and from the payloads. -/
theorem region_fresh (early : Earlier live items) (small : items.length ≤ 1000) :
    StackCopy.DataAllocation (withItems live items) permissions backup regionSize := by
  apply Core.SequencePool.space access (by decide) (by decide) (by decide)
  intro x lo _ held
  have := early x held
  change 0x4300000 ≤ x.toNat at lo
  omega

/-- The stack that the verifier passes on keeps its allocations when the
region is protected too. -/
theorem lockedStack (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (h : MainStack permissions live m sp (headers count) count items) :
    MainStack permissions lockLive m sp (headers count) count items := by
  obtain ⟨pos, fits, header, entries, owned, slots⟩ := h
  refine ⟨pos, fits, header, entries, owned.extended (region_fresh early small), ?_⟩
  rw [lockLive, StackItems.withItems_region]
  exact StackItems.extendFresh slots (region_headers bound)

/-- Every protected byte ends before the first reader buffer. -/
theorem below_reader (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) :
    ∀ x : Word, Eval.Payload.Sequence.occupied lockLive (headers count) count items x →
      x.toNat < 0x4400000 := by
  intro x hx
  rw [Eval.Payload.Sequence.occupied, lockLive, StackItems.withItems_region] at hx
  rcases hx with (old | added) | slot
  · exact early.belowReader small bound x (.inl old)
  · exact (region_range added).2
  exact (Core.SequencePool.in_headers bound slot).2

/-- The first read of the locking script receives fresh storage. -/
theorem reader_runtime (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (s : State) :
    Eval.Payload.Runtime permissions
      (Eval.Payload.Sequence.occupied lockLive (headers count) count items) respond
      (0 + coreAMD64EvalScriptBase) sp low s := by
  intro call _ pc _ top link n pos small' arg
  exact ⟨_, readAt pc top link arg small', VerifyPairExample.resumed _ _ _,
    Core.SequencePool.reader_fresh (cap := 0) access (below_reader early small bound)
      (by decide) pos small'⟩

private theorem split {x : Word} (h : inserting lockLive (reader cap) cap items x) :
    inserting live (reader cap) cap items x ∨ (x - backup).toNat < regionSize := by
  rcases h with ((old | added) | data) | payload
  · exact .inl (.inl (.inl old))
  · exact .inr added
  · exact .inl (.inl (.inr data))
  exact .inl (.inr payload)

/-- The next payload slot stays free. -/
theorem reserved (early : Earlier live items) (small : cap ≤ 520) :
    Reserved items.length (inserting lockLive (reader cap) cap items) := by
  intro x held
  rcases split held with old | added
  · exact early.reserve small x old
  have := region_range added
  omega

/-- A larger array is fresh beside the saved region too. -/
theorem array_fresh (early : Earlier live items) (small : items.length ≤ 1000)
    (legal : cap ≤ 520) :
    StackCopy.DataAllocation
      (StackCopy.beforeMove (inserting lockLive (reader cap) cap items) (headers items.length)
        items.length) permissions (headers (2 * items.length)) (24 * (2 * items.length)) := by
  have old := early.arrayFresh access small legal
    (d := items.length) (count := 2 * items.length) (by omega) le_rfl
  apply StackItems.restrictFresh
    (StackItems.extendFresh old (region_headers (count := 2 * items.length) (by omega)))
  rintro x (held | slot)
  · exact (split held).imp .inl id
  exact .inl (.inr slot)

private theorem lockHeld {a : Word} (fit : a.toNat + n ≤ 0x4000000) :
    Span (inserting lockLive (reader cap) cap items) a n :=
  (held fit).mono fun _ h => .inl (.inl (.inl h))

private theorem growing (ready : Supply s.mem items.length) (early : Earlier live items)
    (small : items.length ≤ 1000) (legal : cap ≤ 520) (size : n ≤ 520) :
    Eval.Payload.FullRuntime permissions (inserting lockLive (reader cap) cap items) respond
      0 move sp low 0x6000 stack (headers items.length) (reader cap) items.length n s := by
  intro call trace _
  have state := ready.path trace
  have fresh := array_fresh early small legal
  have twice : 48 * items.length = 24 * (2 * items.length) := by omega
  have space := ((reserved early legal).array (count := items.length) (by omega)).array
    (count := 2 * items.length) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, arrayRelease _ _⟩
  · rw [twice]
    intro request _ pc _ _ top _ ret arg
    exact ⟨_, headerAt pc top ret arg (by omega), VerifyPairExample.resumed _ _ _, fresh⟩
  · intro fresh mid alloc _
    rw [twice] at alloc ⊢
    obtain ⟨rfl, next⟩ := state.headers (by omega) alloc
    intro request path pc _ _ top _ ret _
    exact (next.path path).payloadCall space small size pc top ret (.inl rfl)
  intro _
  refine ⟨state.2, ?_, separate (by decide) (by decide +kernel) (by decide +kernel),
    ?_, separate (by decide) (by decide) (by decide), fun _ _ => library _⟩
  · exact (lockHeld (by decide +kernel)).mono fun _ h => .inl h
  exact (lockHeld (by decide)).mono fun _ h => .inl h

private theorem filling (ready : Supply s.mem items.length) (early : Earlier live items)
    (small : items.length ≤ 1000) (legal : cap ≤ 520) (size : n ≤ 520) (bound : count ≤ 2000) :
    Eval.Payload.Sequence.SpillRuntime permissions (inserting lockLive (reader cap) cap items)
      respond 0 move sp (headers count) count n s := by
  have kept {a : Word} {k : Nat} (fit : a.toNat + k ≤ 0x4000000)
      (away : DisjointRead (sp - 24) 16 a k) :
      Span (Eval.Payload.Sequence.spareKept (inserting lockLive (reader cap) cap items) sp) a k :=
    have area : Span (inserting lockLive (reader cap) cap items) a k := lockHeld fit
    ⟨area.1, fun i hi => ⟨area.2 i hi, away i hi⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro request path pc _ _ top _ ret _
    refine (ready.path path).payloadCall ?_ small size pc top ret (.inr rfl)
    have safe := (reserved early legal).array bound
    rintro x (prior | slots)
    · exact safe x (.inl prior.1)
    exact safe x (.inr slots)
  · intro _
    refine ⟨ready.2, ?_, ?_, separate (by decide) (by decide) (by decide), library _⟩
    · exact kept (by decide +kernel) (separate (by decide) (by decide +kernel) (by decide +kernel))
    exact kept (by decide) (separate (by decide) (by decide) (by decide))
  intro ptr mid via
  obtain ⟨rfl, _⟩ := ready.payload small (.inr rfl) via
  have addr := Core.SequencePool.payload_nat small
  apply separate (by decide) (by omega)
  left
  exact le_trans (by decide : (sp - 24).toNat + 16 ≤ 0x4000000) (by omega)

/-- The pool answers every request of the next insertion, whether the array
has a free slot or must grow. -/
theorem insertion (ready : Supply s.mem items.length) (early : Earlier live items)
    (small : items.length ≤ 1000) (bound : count ≤ 2000) (legal : cap ≤ 520)
    (size : n ≤ 520) :
    AddRuntime permissions (inserting lockLive (reader cap) cap items) respond 0 move sp low
      0x6000 stack (headers count) (reader cap) items.length count n s := by
  unfold AddRuntime
  split
  · rename_i eq
    rw [← eq]
    exact growing ready early small legal size
  exact filling ready early small legal size bound


end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
