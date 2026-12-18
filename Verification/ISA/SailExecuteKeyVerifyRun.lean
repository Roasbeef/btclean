import SailExecuteKeyVerifyPublic

/-!
  # A connected witness for the public error

  Use the original verified dispatcher and each of the same
  scratch functions when obtaining the error observation.

  Checked claims:
  * Every choice of scratch reaches a public error state.
  * The measured return and message are on that final state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {first second third left right : Memory} {final : State}
  {verdict : Bool}

/-- All five scratch assignments and the selected caller lead
to the same reached error result and transaction readback. -/
def RejectionRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third left right : Memory) (verdict : Bool) (final : State) : Prop :=
  ∃ y result, VerifyRun tx coins i input coin h signature key
    first second third left right y result ∧
    Rejected (verifierMemory tx.body i input input.scriptSig.code.val h) result final ∧
    CallerView tx i input h signature key final.mem ∧ ErrorView final verdict

/-- Every scratch assignment supplies a finite connected path from
the two unlocking items to the selected public rejection. -/
theorem Rejects.witness (run : Rejects tx coins i input coin h signature key verdict)
    (first second third left right : Memory) :
    ∃ final, RejectionRun tx coins i input coin h signature key
      first second third left right verdict final ∧
      final.pc = 0x5000 ∧ (final.regs 10 == 0) = verdict := by
  obtain ⟨y, result, path, final, exit, caller, error⟩ :=
    ThroughVerify.witness run first second third left right
  exact ⟨final, ⟨y, result, path, exit, caller, error⟩, error.1, error.2.2.2.2.2.1⟩

/-- The linked public result retains its caller-visible error,
including both interface words and the actual message. -/
theorem RejectionRun.view (run : RejectionRun tx coins i input coin h signature key
    first second third left right verdict final) : ErrorView final verdict := by
  obtain ⟨_, _, _, _, _, view⟩ := run
  exact view

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Rejects.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RejectionRun.view

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
