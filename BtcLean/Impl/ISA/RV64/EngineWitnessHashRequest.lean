import BtcLean.Impl.ISA.RV64.EngineWitnessHashPop

/-!
  # The selected unlocking key at the RV64 allocation request

  Popping the duplicate leaves the signature and key in the
  main stack, and the handler saves the key's original header.
  The endpoint is runtime.newobject, before a reply or any
  computation of a digest.

  Checked claims:
  * The allocator and handler are executable on the reached state.
  * Reading the saved pointer and length recovers every key byte.
  * Both return links, the engine and the opcode counters survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {s w : State}

/-- The actual allocation request saves the duplicate of the second unlocking item. -/
abbrev AtRequest (sig : List UInt8) (signature key : Script.Token) (s w : State) : Prop :=
  HashRequest permissions (hashBase old) (window 0) 0x6000
    (sliceBase 0xc000 signature.byteSize sig.length key.opcode)
    (word key.data.length) (sliceCapacity signature.byteSize sig.length key.opcode) 2 s w

/-- The engine's depth and nested frame updates preserve the caller's protected reads. -/
theorem AtRequest.keeps (req : AtRequest sig signature key s w)
    (prior : Core.Heap.Preserved live old 296 m s.mem) :
    Core.Heap.Preserved live old 296 m w.mem := by
  have engine : Allocated permissions live old (window 0) 440 :=
    initial.allocate (by decide) (by decide)
  intro a n held gap
  exact (req.keep (outside (by decide) (by decide) held gap)
    ((engine.apart held).storeField 296 8 (by decide))).trans (prior a n held gap)

/-- The allocated stack retains its headers even though the third is now inactive. -/
theorem AtRequest.priorSlots (req : AtRequest sig signature key s w) :
    PriorSlots (window 2) 1003 s.mem w.mem :=
  req.slots (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))

/-- The selected caller reaches the runtime with both lower headers,
the exact popped key bytes and the linked continuations. -/
def RequestRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := HashLayout.memory i count sig (Script.payToPubKeyHashScript h)
  let sp := hashBase old
  ∃ s w, HashRunAt m i sig h signature key s ∧ AtRequest sig signature key s w ∧
    CheckedTrace permissions s w ∧ Core.Heap.Preserved live old 296 m w.mem ∧
    Loaded live old w.mem btcdRV64NewObjectBase btcdRV64NewObject
      (TextAccess permissions btcdRV64NewObjectBase btcdRV64NewObject.size) ∧
    Loaded live old w.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size) ∧
    readLE w.mem (sp + 136) 8 = btcdRV64DispatchOpcodeBase + 2710 ∧
    readLE w.mem (sp + 248) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE w.mem (sp + 288) 8 = window 0 ∧
    readLE w.mem (window 0 + 376) 8 = 2 ∧ readLE w.mem (window 0 + 160) 8 = 1 ∧
    SliceAt w.mem (window 0 + 288) (window 2) 2 1003 ∧
    PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature w.mem ∧
    PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key w.mem ∧
    0 < key.data.length ∧ key.data.length ≤ 520 ∧
    readLE w.mem (sp + 216) 8 = word key.data.length ∧
    readLE w.mem (sp + 224) 8 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    readLE w.mem (sp + 232) 8 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    ∀ j (hj : j < key.data.length),
      w.mem (readLE w.mem (sp + 232) 8 + word j) = key.data[j].toBitVec

/-- The first allocation request in the linked hash handler saves the original key
for any two nonempty unlocking pushes and a P2PKH locking script. -/
theorem request (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    RequestRun i count sig h signature key := by
  have ok := HashLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  have env := (HashLayout.setup ok).1
  obtain ⟨s, run, image⟩ := mapped valid fit unlock size
  obtain ⟨w, req⟩ := run.request image
    (HashLayout.reload ok 27 rfl (text 34 rfl (by decide +kernel)))
    env.jump (HashLayout.guard ok)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, first, second, _, _, _, ret, index, charged⟩ :=
    id run
  have kept := AtRequest.keeps req atCall.kept
  have slots := AtRequest.priorSlots req
  have keyItem := second.keep slots (by decide) kept
  obtain ⟨back, len, cap, ptr, caller, receiver⟩ := req.saved separateHash
  obtain ⟨pos, bound⟩ := unlock.bounds key (by simp)
  refine ⟨s, w, run, req, req.trace, kept, env.allocator.after kept,
    (HashLayout.handler ok).after kept, back.trans ret, caller.trans atCall.links.1,
    receiver, ?_, ?_, req.head separateHash atCall.header, first.keep slots (by decide) kept,
    keyItem, pos, bound, len, cap, ptr, ?_⟩
  · exact (req.keep (separateHash.field 376 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 376) (by decide))).trans charged
  · exact (req.keep (separateHash.field 160 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 160) (by decide))).trans index
  intro j hj
  rw [ptr]
  exact keyItem.2.1 j hj

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
