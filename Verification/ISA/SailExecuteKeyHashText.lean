import SailExecuteKeySpend

/-!
  # Certified images for the first OP_HASH160 request

  The handler, nipN, the linked trampoline and the allocator suffice
  for this segment. The three latter images remain in the loaded DUP
  family at the charged dispatch.

  Checked claims:
  * The four loaded intervals have a gap between each pair.
  * Every decodable halfword of the handler agrees with Sail.
  * The paired caller retains all four certified images.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live)
open PushFixture (ram)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- Fetches for the first allocation request stay inside four
pinned executable intervals. -/
inductive HashImages : Word → Array (BitVec 8) → Prop where
  | handler : HashImages btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
  | nip : HashImages btcdRV64NipNBase btcdRV64NipN
  | jump : HashImages btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  | target : HashImages btcdRV64NewObjectBase btcdRV64NewObject

/-- The four pinned intervals cannot share an instruction fetch. -/
theorem hashGap : Gapped HashImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

/-- Every decodable halfword in the pinned handler agrees with Sail. -/
theorem handlerFetches :
    everyHalfword btcdRV64OpcodeHash160 0 (btcdRV64OpcodeHash160.size / 2) = true := by
  decide +kernel

/-- The actual charged dispatch retains the certified handler and
the three previously checked intervals used by this request. -/
theorem Paired.hashLoaded (run : Paired m i sig h signature key w)
    (handler : NewEngine.Loaded live old w.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess ram btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)) :
    Loaded ram HashImages w.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, loaded⟩ := run
  intro a bytes member
  cases member with
  | handler => exact ⟨handler.2.1, handler.1, _, handlerFetches⟩
  | nip => exact loaded _ _ (.prior .nip (by decide))
  | jump => exact loaded _ _ (.prior (.prior .newJump) (by decide))
  | target => exact loaded _ _ (.prior (.prior .object) (by decide))

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.hashGap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.handlerFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.hashLoaded

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
