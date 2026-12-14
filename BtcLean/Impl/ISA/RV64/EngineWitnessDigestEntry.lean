import BtcLean.Impl.ISA.RV64.EngineWitnessDigestFrame

/-!
  # The selected RV64 key at the linked Hash160 entry

  Checked claims:
  * The actual request and the two mapped type descriptors agree
    on one array of twenty bytes.
  * After a deterministic zeroing allocation the checked caller
    passes the second unlocking payload to scriptcrypto.Hash160.
  * The engine still holds both original items. The hash itself
    has yet to execute.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- The same checked path reaches the hash helper, including the exact
allocator response and all bytes of the original public key slice. -/
def HashAt (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (t : State) : Prop :=
  (∃ s w, HashRunAt m i sig h signature key s ∧ AtRequest sig signature key s w ∧
    ObjectCall permissions (hashBase old + 136) 0x6000 (btcdRV64OpcodeHash160Base + 82)
      btcdRV64DigestTypeBase btcdRV64DigestType 20 w ∧
    DigestInfo w.mem btcdRV64DigestTypeBase btcdRV64ByteTypeBase ∧
    Span permissions.readable btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
    DigestCall sig signature key w t) ∧
  Core.Heap.Preserved live old 296 m t.mem ∧
  Loaded live old t.mem btcdRV64Hash160Base btcdRV64Hash160
    (TextAccess permissions btcdRV64Hash160Base btcdRV64Hash160.size) ∧
  readLE t.mem (t.regs 2 + 104) 8 = window 4 ∧
  (∀ j : Nat, j < 20 → t.mem (window 4 + word j) = 0) ∧
  readLE t.mem (window 0 + 376) 8 = 2 ∧ readLE t.mem (window 0 + 160) 8 = 1 ∧
  SliceAt t.mem (window 0 + 288) (window 2) 2 1003 ∧
  PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature t.mem ∧
  PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key t.mem ∧
  0 < key.data.length ∧ key.data.length ≤ 520 ∧
  ∀ j (hj : j < key.data.length), t.mem (t.regs 10 + word j) = key.data[j].toBitVec

/-- The selected transaction and locking program use the extended hash layout. -/
def HashEntryIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ t, HashAt m i sig h signature key t

/-- The same checkpoint in the original zero-filled caller. -/
def HashEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashEntryIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The concrete descriptor-checked allocation and call to Hash160
retain the same transaction and both script headers. -/
theorem hashHolding {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ t, HashAt initial i sig h signature key t ∧ FromConstructor initial i sig h t.mem := by
  obtain ⟨s, w, run, req, held⟩ := reachDigestHolding valid fit unlock size ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, first, second, _, _, _, _, index, charged⟩ :=
    id run
  have before := AtRequest.keeps req atCall.kept
  have byte := (DigestLayout.reloadIn (a := btcdRV64ByteTypeBase) (code := btcdRV64ByteType)
    ok 46 rfl (descriptor 38 rfl (by decide +kernel))).after before
  obtain ⟨typed, info⟩ := AtRequest.typed req ((DigestLayout.setupIn ok).1.allocator.after before)
    ((DigestLayout.digestIn ok).after before) byte.1
  obtain ⟨t, call⟩ := AtRequest.invokeHash req typed
    ((DigestLayout.codeIn ok 35 rfl (by decide +kernel)).after before)
  have kept := call.kept before
  have slots := AtRequest.priorSlots req
  have top := (second.keep slots (by decide) before).keep call.slots (by decide) kept
  have head := req.head separateHash atCall.header
  obtain ⟨pos, bound⟩ := unlock.bounds key (by simp)
  have fixed : FromConstructor initial i sig h t.mem := by
    apply held.after
    intro a n read
    have prior : Span (prior 4) a n :=
      read.held (priorSpan (by decide)) (priorSpan (by decide))
    refine (call.keep prior (read.apart ?_ ?_)).trans
      (req.keep (read.apart ?_ ?_) read.away.2.2.1)
    all_goals exact separate (by decide) (by decide) (by decide)
  refine ⟨t, ?_, fixed⟩
  refine ⟨⟨s, w, run, req, typed, info, byte.2.1, call⟩, kept,
    (DigestLayout.codeIn ok 25 rfl (by decide +kernel)).after kept, call.saved, call.zeroed,
    (call.engine 376 (by decide)).trans ?_, (call.engine 160 (by decide)).trans ?_,
    ⟨(call.engine 288 (by decide)).trans head.1,
      (call.engine 296 (by decide)).trans head.2.1,
      (call.engine 304 (by decide)).trans head.2.2⟩,
    (first.keep slots (by decide) before).keep call.slots (by decide) kept,
    top, pos, bound, ?_⟩
  · exact (req.keep (separateHash.field 376 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 376) (by decide))).trans charged
  · exact (req.keep (separateHash.field 160 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 160) (by decide))).trans index
  intro j hj
  rw [call.ptr]
  exact top.2.1 j hj

/-- For any two nonempty unlocking pushes, the actual RV64 hash call
receives the second payload, retaining its original size and capacity. -/
theorem hashIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashEntryIn initial i sig h signature key := by
  obtain ⟨t, run, _⟩ := hashHolding valid fit unlock size ok
  exact ⟨t, run⟩

/-- The original caller specializes this path to its initial memory. -/
theorem hash (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashEntry i count sig h signature key :=
  hashIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
