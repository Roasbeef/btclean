import BtcLean.Impl.ISA.X86.EvalPayloadSpareFrame

/-!
  # Both vector readbacks after an in-place x86-64 append

  The iterator spill does not alias the main stack, any array element
  or the new payload. The low four bytes become the active marker.

  Checked claims:
  * The caller sees the old allocation extended by exactly one item.
  * The new item holds the source bytes in disjoint storage.
  * The reader and disjoint live reads survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory}
  {base bias sp buf ptr array elt stack limit : Word} {bytes : List UInt8} {d count cap n k : Nat}
  {s : State}

/-- The outer vector keeps its base and capacity and advances by exactly 24 bytes. -/
theorem spareOuter (head : Output.Header heap stack array elt limit)
    (sep : DisjointRead sp 1848 stack 24) (free : DisjointRead elt 24 stack 24)
    (ptr : Word) (n : Nat) :
    Output.Header (sparePublished heap sp stack elt ptr n) stack array (elt + 24) limit := by
  have first := head.after (out := storeLE 8 heap (elt + 8#64) (ptr + word n))
    fun i hi => ((free.storeField 8 8 (by decide)).field i 8 hi).read_store _ _
  have spill := first.after (out := storeLE 8 _ (sp + 112#64) elt)
    fun i hi => ((sep.storeField 112 8 (by decide)).field i 8 hi).read_store _ _
  exact (spill.setFinish (elt + 24)).after fun i hi =>
    ((sep.storeField 112 4 (by decide)).field i 8 hi).read_store _ _

/-- The new item now names the entire payload, including its last byte. -/
theorem spareInner (head : Output.Header heap elt ptr ptr (ptr + word bytes.length))
    (data : ∀ i, ∀ hi : i < bytes.length, heap (ptr + word i) = bytes[i].toBitVec)
    (gap : DisjointRead elt 24 sp 1848) (free : DisjointRead elt 24 stack 24)
    (slot : DisjointRead ptr bytes.length elt 24) (frame : DisjointRead ptr bytes.length sp 1848)
    (away : DisjointRead ptr bytes.length stack 24) :
    Output.Holds (sparePublished heap sp stack elt ptr bytes.length)
      elt ptr (ptr + word bytes.length) bytes := by
  have next := head.setFinish (ptr + word bytes.length)
  have spill := next.after (out := storeLE 8 _ (sp + 112#64) elt)
    fun i hi => ((gap.flip.storeField 112 8 (by decide)).field i 8 hi).read_store _ _
  have done := spill.after (out := storeLE 8 _ (stack + 8) (elt + 24))
    fun i hi => ((free.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _
  refine ⟨done.after fun i hi =>
    ((gap.flip.storeField 112 4 (by decide)).field i 8 hi).read_store _ _, ?_⟩
  intro i hi
  have eq : readLE (sparePublished heap sp stack elt ptr bytes.length) (ptr + word i) 1 =
      readLE heap (ptr + word i) 1 := by
    unfold sparePublished
    rw [show stack + 8 = stack + 8#64 by rfl]
    rw [((frame.flip.storeField 112 4 (by decide)).field i 1 hi).read_store,
      ((away.flip.storeField 8 8 (by decide)).field i 1 hi).read_store,
      ((frame.flip.storeField 112 8 (by decide)).field i 1 hi).read_store,
      ((slot.flip.storeField 8 8 (by decide)).field i 1 hi).read_store]
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (data i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The new stack entry, prior stack bytes, reader and other retained
reads are observable at the interpreter's next depth test. -/
structure SpareStack (live : Word → Prop) (sp stack array buf ptr : Word)
    (d count cap : Nat) (m out : Memory) (bytes : List UInt8) : Prop where
  /-- The outer stack size rose by one without changing the allocation. -/
  head : Output.Header out stack array (spareSlot array (d + 1)) (spareSlot array count)
  /-- The appended header owns exactly the copied bytes. -/
  item : Output.Holds out (spareSlot array d) ptr (ptr + word bytes.length) bytes
  /-- Every read within the old stack contents is unchanged. -/
  prior : ∀ i k, i + k ≤ 24 * d → readLE out (array + word i) k = readLE m (array + word i) k
  /-- The reader remains reusable, even if its capacity exceeds the payload size. -/
  reader : Output.Holds out (sp + 288#64) buf (buf + word cap) bytes
  /-- The low four bytes of the iterator spill now mark an active branch. -/
  active : (readLE out (sp + 112#64) 4).truncate 32 = -1
  /-- Other live reads survive the two possible runtime responses and the stores. -/
  effects : SpareEffects (spareLive live array count) sp stack (spareSlot array d) m out

/-- The four publication stores establish the new main stack and frame. -/
theorem spareResult (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (alloc : DataAllocation (spareLive live array count) p ptr bytes.length)
    (keep : SpareKept (spareLive live array count) sp (spareSlot array d) m heap)
    (head : Output.Header heap stack array (spareSlot array d) (spareSlot array count))
    (item : Output.Header heap (spareSlot array d) ptr ptr (ptr + word bytes.length))
    (data : ∀ i, ∀ hi : i < bytes.length, heap (ptr + word i) = bytes[i].toBitVec) :
    SpareStack live sp stack array buf ptr d count cap m
      (sparePublished heap sp stack (spareSlot array d) ptr bytes.length) bytes := by
  have effects := keep.published stack ptr bytes.length
  have free := env.slot.2 env.object.2.2.1
  have slot : Span (spareLive live array count) (spareSlot array d) 24 :=
    (bufferLive env.storage).field (24 * d) 24 (by have := env.room; omega)
  have outer := spareOuter head env.object.2.2.2.1 free ptr bytes.length
  rw [show spareSlot array d + 24 = spareSlot array (d + 1) from spareNext _ _] at outer
  refine ⟨outer, spareInner item data (env.slot.2 env.frame.2.2) free (alloc.apart slot)
    (alloc.apart (env.frame.2.2.mono (fun _ h => .inl h)))
    (alloc.apart (env.object.2.2.1.mono (fun _ h => .inl h))),
    effects.prior env, effects.reader env, ?_, effects⟩
  rw [sparePublished, Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Payload
