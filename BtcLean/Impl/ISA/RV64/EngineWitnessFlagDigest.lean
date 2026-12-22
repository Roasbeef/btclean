import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRequest

/-!
  # The selected key at the RV64 Hash160 entry with consensus flags

  Reuse the allocator contract on its actual request. The reply
  zeroes the fifth object and resumes at the linked handler. The
  handler then passes the saved key slice to Hash160.

  Checked claims:
  * Both mapped type descriptors agree with the reached request.
  * The two original items, code and fixed fields remain available.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v : State}

/-- The flagged path follows one pop, a descriptor-checked allocation
and the linked handler's call to Hash160 on the selected key. -/
structure EnteredHash (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s t v w y : State) : Prop where
  /-- The first two locking opcodes dispatch the hash handler. -/
  dispatch : Dispatched m sig hash signature key s t v
  /-- The handler saves the duplicate and requests an allocation. -/
  request : AtRequest sig signature key v w
  /-- The reached allocator consumes the linked twenty-byte array descriptor. -/
  typed : ObjectCall permissions (hashBase old + 136) 0x6000 (btcdRV64OpcodeHash160Base + 82)
    btcdRV64DigestTypeBase btcdRV64DigestType 20 w
  /-- The type references the pinned byte element. -/
  info : DigestInfo w.mem btcdRV64DigestTypeBase btcdRV64ByteTypeBase
  /-- The element descriptor is readable at the request. -/
  element : Span permissions.readable btcdRV64ByteTypeBase btcdRV64ByteType.size
  /-- The deterministic reply and the handler's checked instructions reach Hash160. -/
  call : DigestCall sig signature key w y
  /-- The engine, result area and both original items remain available. -/
  data : HashLive m y.mem sig signature key
  /-- The engine retains its original configuration and reset code separator. -/
  fixed : Locked (window 0) (window 1) s.mem y.mem

/-- The linked handler obtains a fresh result object and passes the
selected key to Hash160 while retaining both original scriptSig items. -/
theorem Dispatched.digest (path : Dispatched m sig hash signature key s t v)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ w y, EnteredHash m sig hash signature key s t v w y := by
  obtain ⟨w, req⟩ := path.request ok
  have before := AtRequest.keeps req path.call.kept
  have byte := (DigestLayout.reloadIn (a := btcdRV64ByteTypeBase) (code := btcdRV64ByteType)
    ok 46 rfl (descriptor 38 rfl (by decide +kernel))).after before
  obtain ⟨typed, info⟩ := AtRequest.typed req ((DigestLayout.setupIn ok).1.allocator.after before)
    ((DigestLayout.digestIn ok).after before) byte.1
  obtain ⟨y, call⟩ := AtRequest.invokeHash req typed
    ((DigestLayout.codeIn ok 35 rfl (by decide +kernel)).after before)
  have kept := call.kept before
  have slots := AtRequest.priorSlots req
  have head := req.head separateHash path.call.header
  refine ⟨w, y, path, req, typed, info, byte.2.1, call, ?_, ?_⟩
  · refine ⟨kept, (DigestLayout.codeIn ok 25 rfl (by decide +kernel)).after kept,
      (call.engine 376 (by decide)).trans ?_, (call.engine 160 (by decide)).trans ?_,
      ⟨(call.engine 288 (by decide)).trans head.1,
        (call.engine 296 (by decide)).trans head.2.1,
        (call.engine 304 (by decide)).trans head.2.2⟩,
      (path.signatureItem.keep slots (by decide) before).keep call.slots (by decide) kept,
      (path.keyItem.keep slots (by decide) before).keep call.slots (by decide) kept,
      call.zeroed⟩
    · exact (req.keep (separateHash.field 376 8 (by decide))
        (DisjointRead.atOffsets (window 0) (dst := 296) (src := 376) (by decide))).trans
          path.call.charged
    exact (req.keep (separateHash.field 160 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 160) (by decide))).trans
        path.call.opcode
  apply path.fixed.after
  intro a n read
  have protectedRead : Span (prior 4) a n :=
    read.held (priorSpan (by decide)) (priorSpan (by decide))
  refine (call.keep protectedRead (read.apart ?_ ?_)).trans
    (req.keep (read.apart ?_ ?_) read.away.2.2.1)
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
