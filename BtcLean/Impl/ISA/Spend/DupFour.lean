import BtcLean.Impl.ISA.Spend.DupSpends
import BtcLean.Impl.ISA.RV64.VerifyDupFixture
import BtcLean.Impl.ISA.X86.VerifyDupPool

/-!
  # Four linked returns for a push followed by OP_DUP

  With all flags clear, one selected scriptSig pushes the item and
  the spent output duplicates it. Both btcd callers share the source
  bytes between stack slots. Both Core callers use a fresh copy.

  Checked claims:
  * All four returns agree with the independent Script verdict,
    which equals the truth of the unlocking payload.
  * The weight limit of a block containing the transaction suffices
    for both Go callers' input arrays.
-/

namespace BtcLean.Impl.ISA.Spend.DupFixture

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first : UInt8} {rest : List UInt8} {token : Script.Token}

open RV64.VerifySequenceFixture RV64.VerifySequencePool in
/-- The concrete RV64 verifier executes the unlocking push, then OP_DUP,
and returns after releasing the stack and its two payloads. -/
def CoreRV64 (sig bytes : List UInt8) (ok : Bool) : Prop :=
  RV64.Verify.DupRun permissions live live RV64.VerifyWitness.fill 0x5300 respond 0
    RV64.VerifyWitness.sp RV64.VerifyWitness.low 0x6028 regs
    (RV64.VerifySplitFixture.memory sig [118]) bytes ok

open X86 X86.Verify X86.Verify.SequencePool in
open X86.VerifyWitness (sp low) in
/-- The x86-64 verifier executes both scripts, then releases the
duplicated stack and reports the verdict to its concrete caller. -/
def CoreX86 (sig bytes : List UInt8) (ok : Bool) : Prop :=
  let m := X86.Verify.SequencePool.Split.memory sig [118]
  ∃ fresh ptr s array address t u,
    SplitPath permissions live respond 0 move sp low 0x6000 0xc0ffee registers .unknown m
      fresh ptr bytes s ∧
    DupPushed permissions live respond 0 move sp low 0x6000 (registers 9) fresh ptr
      array address bytes s t ∧
    CheckedTrace permissions t u ∧
    ThroughStack permissions live respond (0 + SpendImages.coreAMD64VerifyScriptBase) sp array 2
      [(ptr, bytes), (address, bytes)] u
      (Returned registers live m sp low 0x6000 0x5000 ok
        (pushStatus (Script.castToBool bytes) ok))

/-- Both btcd engines and both Core verifiers return the same
verdict for the actual selected script pair. -/
def FourRuns (i count : Nat) (sig bytes : List UInt8) (ok : Bool) : Prop :=
  Runs i count sig ok ∧ CoreRV64 sig bytes ok ∧ CoreX86 sig bytes ok

/-- With a single nonempty unlocking push and OP_DUP, all four
linked returns agree with the independent rule for that payload. -/
theorem agree_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (token, []))
    (nonempty : 0 < token.data.length) (limit : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      FourRuns i tx.body.inputs.val.length (first :: rest) token.data
        (Script.scriptCheck .none coins i tx) := by
  obtain ⟨truth, go⟩ := agree fit ordered selected spent sig pk unlock nonempty limit
  exact ⟨truth, go,
    RV64.VerifyDupFixture.agrees ordered selected spent sig pk unlock nonempty limit,
    X86.Verify.SequencePool.Dup.agrees ordered selected spent sig pk unlock nonempty limit⟩

/-- The block weight bound supplies the input count bound for
the same selected input and all four verdicts. -/
theorem agree_four_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (token, []))
    (nonempty : 0 < token.data.length) (limit : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      FourRuns i tx.body.inputs.val.length (first :: rest) token.data
        (Script.scriptCheck .none coins i tx) :=
  agree_four (SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    unlock nonempty limit

end BtcLean.Impl.ISA.Spend.DupFixture
