import SailExecuteKeyHashPair

/-!
  # The live descriptor of the paired digest allocation

  Both the array descriptor and its element descriptor are present
  in the selected caller memory. Their sizes and the actual register
  argument determine the allocation width.

  Checked claims:
  * The pop preserves the original memory outside the caller frame.
  * The reached allocation names a 20-byte array of bytes. Both
    descriptors are readable in ordinary RAM.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live permissions)
open PushFixture (ram ordinary below)
open EngineWitness (Segment)
open Execute (hashBase)
open EngineWitness.KeyHash (AtRequest separateHash)
open Tokenizer (sliceCapacity sliceBase)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The original caller image survives the stores in the pop,
return and spill path outside its stack frame. -/
theorem Requested.kept (request : Requested m i sig h signature key s w) :
    Core.Heap.Preserved live old 296 m w.mem := by
  obtain ⟨_, _, _, _, ⟨_, _, post⟩, _⟩ := request.dispatch
  exact AtRequest.keeps request.client post.kept

/-- The checked call receives the actual 20-byte array descriptor.
The supplied byte and array descriptors are readable in ordinary RAM. -/
theorem Requested.typed (request : Requested m i sig h signature key s w)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    NewEngine.ObjectCall permissions (hashBase old + 136) 0x6000
      (btcdRV64OpcodeHash160Base + 82) btcdRV64DigestTypeBase btcdRV64DigestType 20 w ∧
    DigestInfo w.mem btcdRV64DigestTypeBase btcdRV64ByteTypeBase ∧
    Span ram.readable btcdRV64DigestTypeBase btcdRV64DigestType.size ∧
    Span ram.readable btcdRV64ByteTypeBase btcdRV64ByteType.size := by
  have original := request.kept
  have byte := (EngineWitness.DigestLayout.reloadIn
    (a := btcdRV64ByteTypeBase) (code := btcdRV64ByteType) ok 46 rfl
    (EngineWitness.descriptor 38 rfl (by decide +kernel))).after original
  obtain ⟨typed, info⟩ := AtRequest.typed request.client
    ((EngineWitness.DigestLayout.setupIn ok).1.allocator.after original)
    ((EngineWitness.DigestLayout.digestIn ok).after original) byte.1
  exact ⟨typed, info, below (by decide +kernel), below (by decide +kernel)⟩

/-- The request saves the real second payload, including its
length, capacity, pointer and every byte. -/
theorem Requested.saved (request : Requested m i sig h signature key s w) :
    let sp := hashBase old
    readLE w.mem (sp + 216) 8 = word key.data.length ∧
      readLE w.mem (sp + 224) 8 = sliceCapacity signature.byteSize sig.length key.opcode ∧
      readLE w.mem (sp + 232) 8 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
      ∀ j (hj : j < key.data.length),
        w.mem (readLE w.mem (sp + 232) 8 + word j) = key.data[j].toBitVec := by
  obtain ⟨_, _, _, _, checked, _⟩ := request.dispatch
  obtain ⟨_, _, copy, _⟩ := checked.items
  have kept := copy.keep (AtRequest.priorSlots request.client) (by decide) request.kept
  obtain ⟨_, len, cap, ptr, _⟩ := request.narrow.saved separateHash
  refine ⟨len, cap, ptr, ?_⟩
  intro j hj
  rw [ptr]
  exact kept.2.1 j hj

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Requested.kept
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Requested.typed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Requested.saved

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
