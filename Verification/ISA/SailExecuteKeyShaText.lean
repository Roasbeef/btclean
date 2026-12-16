import SailExecuteKeyHashSpend

/-!
  # Hash160 and the SHA-256 trampoline under Sail

  Only Hash160 and the trampoline supply client instructions before
  the SHA-256 call. The callee's own bytes remain pinned as a service
  entry. Pair every decodable halfword of both client intervals.

  Checked claims:
  * The two executable intervals have a gap. Every decodable halfword
    in each agrees with Sail.
  * Their mapping and access rights hold at the selected Hash160 call.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open EngineWitness (Segment)
open EngineWitness.KeyHash (HashAt)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {t : State} {a b : State}

/-- The client transfers to SHA-256 through its pinned trampoline. -/
inductive ShaImages : Word → Array (BitVec 8) → Prop where
  | caller : ShaImages btcdRV64Hash160Base btcdRV64Hash160
  | jump : ShaImages btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline

/-- Only the caller and its trampoline may supply instruction bytes
before entering SHA-256. -/
abbrev shaPolicy : Permissions := withinImages ram ShaImages

/-- No instruction fetch can cross between the two intervals. -/
theorem shaGap : Gapped ShaImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

/-- Every decodable halfword in the caller agrees with Sail. -/
theorem hashFetches :
    everyHalfword btcdRV64Hash160 0 (btcdRV64Hash160.size / 2) = true := by
  decide +kernel

/-- Every decodable halfword of the trampoline agrees with Sail. -/
theorem trampolineFetches :
    everyHalfword btcdRV64Sha256Trampoline 0 (btcdRV64Sha256Trampoline.size / 2) = true := by
  decide +kernel

/-- The actual helper entry preserves both certified images from
the original selected spend. -/
theorem shaLoaded (run : HashAt m i sig h signature key t)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    Loaded ram ShaImages t.mem := by
  obtain ⟨_, kept, code, _⟩ := run
  intro a bytes member
  cases member with
  | caller => exact ⟨code.2.1, code.1, _, hashFetches⟩
  | jump =>
    have stub := (EngineWitness.DigestLayout.codeIn ok
      (a := btcdRV64Sha256TrampolineBase) (bytes := btcdRV64Sha256Trampoline)
      19 rfl (by decide +kernel)).after kept
    exact ⟨stub.2.1, stub.1, _, trampolineFetches⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.shaGap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.hashFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.trampolineFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.shaLoaded

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
