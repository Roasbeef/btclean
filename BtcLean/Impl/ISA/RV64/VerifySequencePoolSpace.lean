import BtcLean.Impl.ISA.RV64.VerifySequencePoolAllocate

/-!
  # Realizing first and subsequent payload insertions

  The first array allocation resets the private depth to zero.
  A full stack obtains a fresh doubled array. A stack with room
  only needs the next payload slot. The latter keeps even the
  two spill slots which the allocation contract permits it to use.

  Checked claims:
  * The first stack insertion can allocate both the header and data.
  * Each subsequent reached insertion has valid runtime responses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open SequencePool
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (allocate)
open Eval.Numeric (ViaNew)

variable {keep live : Word → Prop} {s t u : State} {top ptr link : Word}
  {d n count cap : Nat}

open Eval.Payload (withBuffer)
open Eval.Payload.Sequence (InsertHeap during retain SpareNew)
open StackCopy (beforeMove bothArrays)

variable {items : Items} {sp : Word}

/-- The first array request initializes the private index, so
no condition on the prior private word is needed. -/
theorem initial (low : Low live) (size : n ≤ 520) (sp : Word) (s : State) :
    Eval.Payload.Allocations permissions live respond coreRV64EvalScriptBase sp n s := by
  intro buf start read _ _
  obtain ⟨addr, _⟩ := readerAddress read size
  subst buf
  have taken : Reserved 0 (withBuffer live (reader n) n) :=
    fun a held => low.empty.reserve size a (.inl held)
  constructor
  · intro call _ pc _ _ _ _ ra arg
    exact ⟨_, headerReply (count := 1) pc ra arg (by decide),
      given_abi taken (by decide) .., low.firstHeader access size⟩
  intro fresh back call path _ trace pc _ _ _ _ ra _ _ _
  obtain ⟨addr, mark⟩ := headerAddress (count := 1) path (by decide)
  subst fresh
  exact ⟨_, dataReply (d := 0) pc (.inl ra) ((unchanged trace).trans mark),
    given_abi (taken.array (count := 1) (by decide)) (by decide) ..,
    low.firstPayload access size size⟩

/-- A full stack records the old count in its doubled-array request. -/
theorem largerAddress (path : ViaNew permissions keep respond coreRV64OperatorNewBase
    (coreRV64StackCopyBase + 446) top (word (48 * d)) ptr s t) (small : d ≤ 1000) :
    ptr = headers (2 * d) ∧ index t.mem = d := by
  rw [show 48 * d = 24 * (2 * d) by omega] at path
  simpa only [show 2 * d / 2 = d by omega] using headerAddress path (by omega)

/-- The existing allocation service handles a doubled array with
any caller reservation that admits both fresh allocations. -/
theorem growReserved (small : items.length ≤ 1000)
    (reserve : Reserved items.length (retain live items (reader cap) cap))
    (header : Heap.Fresh (beforeMove (retain live items (reader cap) cap)
        (headers items.length) items.length) permissions.readable permissions.writable
      0 0 (headers (2 * items.length)) (48 * items.length))
    (size : n ≤ 520) (sp : Word) (s : State) :
    let held := retain live items (reader cap) cap
    let entry := coreRV64EvalScriptBase + -0x4b752
    let array := headers items.length
    StackCopy.GrowRuntime permissions (beforeMove held array items.length)
      respond entry (sp + -112) items.length s ∧
    StackCopy.GrowDataRuntime permissions held respond entry (sp + -112)
      array items.length n s ∧
    StackCopy.GrowRelease permissions held respond entry 0x5300 (sp + -112)
      array (reader cap) items.length n s := by
  have keep := reserve.array (count := items.length) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro call _ pc _ _ _ _ ra arg
    rw [show 48 * items.length = 24 * (2 * items.length) by omega] at arg
    exact ⟨_, headerReply pc ra arg (by omega), given_abi keep small .., header⟩
  · intro dest first call path _ trace pc _ _ _ _ ra _ _ _
    obtain ⟨addr, depth⟩ := largerAddress path small
    subst dest
    have held := keep.array (count := 2 * items.length) (by omega)
    rw [show 24 * (2 * items.length) = 48 * items.length by omega] at held
    have data := held.payloadFresh access small size
    exact ⟨_, dataReply pc (.inl ra) ((unchanged trace).trans depth),
      given_abi held small .., data⟩
  intro _ _ _ _ _ _ _ call req
  exact ⟨_, atDelete req.2.1, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A full stack can allocate a double-size array, copy the next
payload and release the old array. The size of the reached header
request recovers the prior depth for any calling opcode. -/
theorem growAt (early : Earlier live items) (small : items.length ≤ 1000)
    (legal : cap ≤ 520) (size : n ≤ 520) (sp : Word) (s : State) :
    let held := retain live items (reader cap) cap
    let entry := coreRV64EvalScriptBase + -0x4b752
    let array := headers items.length
    StackCopy.GrowRuntime permissions (beforeMove held array items.length)
      respond entry (sp + -112) items.length s ∧
    StackCopy.GrowDataRuntime permissions held respond entry (sp + -112)
      array items.length n s ∧
    StackCopy.GrowRelease permissions held respond entry 0x5300 (sp + -112)
      array (reader cap) items.length n s := by
  exact growReserved small (early.reserve legal) (early.growth access small legal size).1
    size sp s

/-- Only an insertion with spare capacity requires a prior index.
A full array records the old depth in its doubled-size request. -/
theorem insertionAt (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (legal : cap ≤ 520) (size : n ≤ 520)
    (mark : items.length ≠ count → index s.mem = items.length) :
    InsertHeap permissions (retain live items (reader cap) cap) respond coreRV64EvalScriptBase
      0x5300 (headers count) (reader cap) items.length count n s := by
  have keep := (early.reserve legal).array bound
  rw [InsertHeap]
  split
  · rename_i full
    subst count
    exact ⟨fun _ _ _ => moves _, fun _ _ _ => growAt early small legal size _ _⟩
  rename_i spare
  refine ⟨?_, fun _ => moves _⟩
  intro call trace pc _ _ _ _ ra _
  have held : Reserved items.length
      (withBuffer (during (retain live items (reader cap) cap) (s.regs 2))
        (headers count) (24 * count)) := fun a h => keep a (h.imp_left And.left)
  exact ⟨_, dataReply pc (.inr ra) ((unchanged trace).trans (mark spare)),
    given_abi held small .., keep.payloadFresh access small size⟩

/-- Every bounded stack prefix has the required insertion responses
with the indicated capacity, reader and private depth. -/
theorem insertion (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) (legal : cap ≤ 520) (size : n ≤ 520)
    (mark : index s.mem = items.length) :
    InsertHeap permissions (retain live items (reader cap) cap) respond coreRV64EvalScriptBase
      0x5300 (headers count) (reader cap) items.length count n s :=
  insertionAt early small bound legal size (fun _ => mark)

end BtcLean.Impl.ISA.RV64.VerifySequencePool
