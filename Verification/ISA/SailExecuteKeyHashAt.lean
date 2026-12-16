import SailExecuteKeyHashGrant

/-!
  # The original P2PKH caller at the paired Hash160 entry

  Retain the constructor across the real pop and zeroing allocation.
  The surviving lower stack slot and the popped key have the same
  payload in the reached memory.

  Checked claims:
  * The fixed transaction and script headers are unchanged.
  * The paired state gives the original checked HashAt, including
    the zeroed destination, both items and all key argument bytes.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (live prior priorSpan)
open Spend (PushSequence)
open EngineWitness (Segment)
open EngineWitness.KeyHash (AtRequest separateHash FromConstructor HashAt)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The allocator, caller and spill stores leave the original
constructor state available at the linked Hash160 entry. -/
theorem Invoked.constructorKept (run : Invoked m i sig h signature key s w t) :
    FromConstructor m i sig h t.mem := by
  apply run.request.dispatch.constructorKept.after
  intro a n read
  have region : Span (prior 4) a n :=
    read.held (priorSpan (by decide)) (priorSpan (by decide))
  refine (run.call.keep region (read.apart ?_ ?_)).trans
    (run.request.client.keep (read.apart ?_ ?_) read.away.2.2.1)
  all_goals exact EngineWitness.separate (by decide) (by decide) (by decide)

/-- The same paired call satisfies the checked HashAt contract for
the actual key, live constructor and zeroed twenty-byte output. -/
theorem Invoked.client (invoked : Invoked m i sig h signature key s w t)
    (unlock : PushSequence sig [signature, key])
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashAt m i sig h signature key t := by
  obtain ⟨request, _, call⟩ := invoked
  have run := request.dispatch.client
  obtain ⟨_, _, _, _, _, _, _, _, _, _, atCall, first, second, _, _, _, _, index, charged⟩ :=
    id run
  have before := request.kept
  obtain ⟨typed, info, _, byte⟩ := request.typed ok
  have req := request.client
  have kept := call.kept before
  have slots := AtRequest.priorSlots req
  have top := (second.keep slots (by decide) before).keep call.slots (by decide) kept
  have head := req.head separateHash atCall.header
  obtain ⟨pos, bound⟩ := unlock.bounds key (by simp)
  refine ⟨⟨s, w, run, req, typed, info, byte.mono within.2.1, call⟩, kept,
    (EngineWitness.DigestLayout.codeIn ok 25 rfl (by decide +kernel)).after kept,
    call.saved, call.zeroed, (call.engine 376 (by decide)).trans ?_,
    (call.engine 160 (by decide)).trans ?_, ⟨(call.engine 288 (by decide)).trans head.1,
      (call.engine 296 (by decide)).trans head.2.1,
      (call.engine 304 (by decide)).trans head.2.2⟩,
    (first.keep slots (by decide) before).keep call.slots (by decide) kept,
    top, pos, bound, ?_⟩
  · exact (req.keep (separateHash.field 376 8 (by decide))
      (DisjointRead.atOffsets (EngineWitness.window 0) (dst := 296)
        (src := 376) (by decide))).trans charged
  · exact (req.keep (separateHash.field 160 8 (by decide))
      (DisjointRead.atOffsets (EngineWitness.window 0) (dst := 296)
        (src := 160) (by decide))).trans index
  intro j hj
  rw [call.ptr]
  exact top.2.1 j hj

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Invoked.constructorKept
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Invoked.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
