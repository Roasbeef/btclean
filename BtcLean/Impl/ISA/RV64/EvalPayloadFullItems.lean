import BtcLean.Impl.ISA.RV64.EvalPayloadFull
import BtcLean.Impl.ISA.Core.StackItemsRelease

/-!
  # RV64 pushes preserve an arbitrary stack of payloads

  The two paths differ in whether the array moves. Their common
  result pairs every earlier payload pointer with its exact bytes,
  followed by the fresh copy at the new top. The array remains
  outside every payload allocation.

  Checked claims:
  * A push at full capacity retains each previous payload and doubles capacity.
  * An in-place push retains each previous payload and reuses the same array.
  * Both cases preserve the ownership needed for a later push or destruction.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open StackCopy (beforeMove bothArrays)
open StackItems (Items Contents Owned withItems withRegion)

variable {p : Permissions} {live : Word → Prop} {items : Items} {m out : Memory}
  {r : Nat → Word} {old array buf ptr : Word} {count cap : Nat} {bytes : List UInt8}

/-- The final array and the chronological list of its payloads
satisfy the same memory and ownership conditions after either push. -/
def Appended (p : Permissions) (live : Word → Prop) (m : Memory) (array : Word)
    (count : Nat) (items : Items) : Prop :=
  Contents m array items ∧ Owned live p.readable p.writable items ∧
    Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * count)

/-- Growth relocates the previous headers and preserves their payload
bytes. The new array owns twice the prior number of slots. -/
theorem Full.Result.appendItems
    (result : Full.Result (withItems live items) r old array buf ptr items.length cap bytes m out)
    (contents : Contents m old items) (owned : Owned live p.readable p.writable items)
    (frame : Span live (r 2 + -112) 112) (stack : Span live (r 9) 24)
    (pos : 0 < bytes.length)
    (slots : Heap.Fresh (beforeMove (withItems live items) old items.length)
      p.readable p.writable 0 0 array (48 * items.length))
    (data : Heap.Fresh (bothArrays (withItems live items) old array items.length)
      p.readable p.writable 0 0 ptr bytes.length) :
    Appended p live out array (2 * items.length) (items ++ [(ptr, bytes)]) := by
  have space : Heap.Fresh (withItems live items) p.readable p.writable 0 0
      array (48 * items.length) := freshPrior slots (fun _ h => .inl h)
  have fresh : Heap.Fresh (withRegion (withItems live items) array (48 * items.length))
      p.readable p.writable 0 0 ptr bytes.length :=
    freshPrior data (fun _ h => h.imp_left (fun keep => .inl keep))
  have retained := owned.framed frame stack result.kept
  refine ⟨contents.append result.earlier retained result.top, ?_⟩
  rw [← Nat.mul_assoc]
  exact owned.appendWithArray pos space fresh

/-- An in-place push keeps the array allocation and every earlier
payload. Only the new payload requires fresh storage. -/
theorem Spare.Result.appendItems
    (result : Spare.Result (withItems live items) r array buf ptr items.length count cap
      bytes m out)
    (contents : Contents m array items) (owned : Owned live p.readable p.writable items)
    (stack : Span live (r 9) 24) (pos : 0 < bytes.length)
    (slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * count))
    (data : Heap.Fresh (withBuffer (withItems live items) array (24 * count))
      p.readable p.writable 0 0 ptr bytes.length) :
    Appended p live out array count (items ++ [(ptr, bytes)]) := by
  have retained := owned.protectedReads (m := m) (out := out) fun a k span gap =>
    result.kept a k span ((gap _ _ stack).storeField 8 8 (by decide))
  exact ⟨contents.append result.earlier retained result.top, owned.appendWithArray pos slots data⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
