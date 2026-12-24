import BtcLean.Impl.ISA.RV64.VerifyStackLock

/-!
  # The saved stack during the locking interpreter

  The locking interpreter may not write to the verifier's copy of the
  stack. The copy lives between the largest header array and the first
  reader buffer, so every request of the allocation pool still gets the
  answer it had without the copy.

  Checked claims:
  * The whole region of the copy is separate from the active stack.
  * The pool supplies the reader and every insertion next to the copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open SequencePool (headers Earlier Reserved reader payload)
open StackItems (Items withItems withRegion)
open Eval.Payload (withBuffer)
open Eval.Payload.Sequence (during protect retain InsertHeap Inherited)
open VerifySequenceFixture (live)
open VerifySequencePool (permissions respond access index)
open Flagged (backup)

set_option maxRecDepth 65536

variable {s : State} {m : Memory} {r : Nat → Word} {items : Items} {cap count n : Nat}

/-- The locking interpreter protects the caller's bytes and the region that
holds the verifier's copy. -/
def lockLive : Word → Prop := withRegion live backup regionSize

/-- Everything protected by the unlocking call is still protected. -/
theorem moreLive (x : Word) (h : live x) : lockLive x := .inl h

/-- The region lies above every header array and below every reader buffer. -/
theorem region_range {x : Word} (h : (x - backup).toNat < regionSize) :
    0x4300000 ≤ x.toNat ∧ x.toNat < 0x4400000 := by
  have bounds := SequencePool.region (by decide : backup.toNat + regionSize ≤ 2 ^ 64) h
  change 0x4300000 ≤ x.toNat ∧ x.toNat < 0x4300000 + 0x90000 at bounds
  omega

/-- No header array meets the region. -/
theorem region_headers (bound : count ≤ 2000) :
    DisjointRead backup regionSize (headers count) (24 * count) := by
  have addr := SequencePool.headers_nat bound
  apply EngineWitness.separate (by decide) (by omega)
  right
  change _ ≤ 0x4300000
  omega

/-- The region is separate from the caller's data and from the payloads. -/
theorem region_fresh (early : Earlier live items) (small : items.length ≤ 1000) :
    Heap.Fresh (withItems live items) permissions.readable permissions.writable
      0 0 backup regionSize := by
  apply SequencePool.space access (by decide) (by decide) (by decide)
  intro x lo _ held
  have := early x held
  change 0x4300000 ≤ x.toNat at lo
  omega

/-- The stack that the verifier passes on keeps its allocations when the
region is protected too. -/
theorem inherited (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (h : Inherited permissions live m r items (headers count) count) :
    Inherited permissions lockLive m r items (headers count) count := by
  obtain ⟨pos, fits, header, ⟨entries, owned, slots⟩, position, marker⟩ := h
  refine ⟨pos, fits, header, ⟨entries, owned.extended (region_fresh early small), ?_⟩,
    position.mono moreLive, marker.mono moreLive⟩
  rw [lockLive, StackItems.withItems_region]
  exact StackItems.extendFresh slots (region_headers bound)

/-- Every protected byte ends before the first reader buffer. -/
theorem below_reader (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) :
    ∀ x, protect lockLive items (headers count) count x → x.toNat < 0x4400000 := by
  intro x hx
  rw [protect, lockLive, StackItems.withItems_region] at hx
  rcases hx with (old | added) | slot
  · exact early.belowReader small bound x (.inl old)
  · exact (region_range added).2
  · exact (SequencePool.in_headers bound slot).2

/-- The next payload slot stays free. -/
theorem reserved (early : Earlier live items) (small : cap ≤ 520) :
    Reserved items.length (retain lockLive items (reader cap) cap) := by
  rintro x (((old | added) | data) | payload)
  · exact early.reserve small x (.inl (.inl old))
  · exact .inr ⟨le_trans (by decide : 0x4200000 ≤ 0x4300000) (region_range added).1,
      (region_range added).2.trans_le (by decide)⟩
  · exact early.reserve small x (.inl (.inr data))
  · exact early.reserve small x (.inr payload)

/-- The pool answers every request of the next insertion, whether the array
has a free slot or must grow. -/
theorem insertion (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (legal : cap ≤ 520) (size : n ≤ 520)
    (mark : items.length ≠ count → index s.mem = items.length) :
    InsertHeap permissions (retain lockLive items (reader cap) cap) respond
      coreRV64EvalScriptBase 0x5300 (headers count) (reader cap) items.length count n s := by
  have base := reserved early legal
  have keep := base.array bound
  rw [InsertHeap]
  split
  · rename_i full
    subst count
    refine ⟨fun _ _ _ => VerifySequencePool.moves _, fun _ _ _ =>
      VerifySequencePool.growReserved small base ?_ size _ _⟩
    have old := (early.growth access small legal size).1
    apply StackItems.restrictFresh
      (StackItems.extendFresh old (addr := backup) (n := regionSize) ?_)
    · rintro x ((((h | h) | h) | h) | h)
      · exact .inl (.inl (.inl (.inl h)))
      · exact .inr h
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
    have gap := region_headers (count := 2 * items.length) (by omega)
    rwa [show 24 * (2 * items.length) = 48 * items.length by omega] at gap
  rename_i spare
  refine ⟨?_, fun _ => VerifySequencePool.moves _⟩
  intro call trace pc _ _ _ _ ra _
  have held : Reserved items.length
      (withBuffer (during (retain lockLive items (reader cap) cap) (s.regs 2))
        (headers count) (24 * count)) := fun a h => keep a (h.imp_left And.left)
  exact ⟨_, VerifySequencePool.dataReply pc (.inr ra)
      ((VerifySequencePool.unchanged trace).trans (mark spare)),
    VerifySequencePool.given_abi held small .., keep.payloadFresh access small size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
