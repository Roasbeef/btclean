import BtcLean.Impl.ISA.Spend.SplitSpends
import BtcLean.Impl.ISA.RV64.VerifySplitFixture
import BtcLean.Impl.ISA.X86.VerifySplitPool

/-!
  # Four linked returns across a nonempty script boundary

  The same selected scriptSig and locking bytes determine both btcd
  callers and both Core verifiers. Each script has one nonempty push.
  The unlocking payload survives the switch and the second item
  determines the verdict with all flags clear.

  Checked claims:
  * All four binaries return scriptCheck for these inputs.
  * Block weight suffices for the input count bound on the two Go callers.
-/

namespace BtcLean.Impl.ISA.Spend.SplitFixture

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first op : UInt8} {rest tail : List UInt8} {left token : Script.Token}

open RV64.VerifySequenceFixture RV64.VerifySequencePool in
/-- Both RV64 interpreter returns and the subsequent verifier return
on a concrete caller with distinct unlocking and locking bytes. -/
def CoreRV64 (sig pk first second : List UInt8) (ok : Bool) : Prop :=
  RV64.Verify.SplitRun permissions live live RV64.VerifyWitness.fill 0x5300 respond 0
    RV64.VerifyWitness.sp RV64.VerifyWitness.low 0x6028 regs
    (RV64.VerifySplitFixture.memory sig pk) first second ok

open X86 X86.Verify X86.Verify.SequencePool in
open X86.VerifyWitness (sp low) in
/-- The x86-64 verifier grows the same two-item stack and returns
to the concrete caller after destroying both items. -/
def CoreX86 (sig pk first second : List UInt8) (ok : Bool) : Prop :=
  let m := X86.Verify.SequencePool.Split.memory sig pk
  ∃ fresh ptr s array address t u,
    SplitPath permissions live respond 0 move sp low 0x6000 0xc0ffee registers .unknown m
      fresh ptr first s ∧
    SplitPushed permissions live respond 0 move sp low 0x6000 (registers 9) fresh ptr
      array address first second s t ∧
    CheckedTrace permissions t u ∧
    ThroughStack permissions live respond (0 + SpendImages.coreAMD64VerifyScriptBase) sp array 2
      [(ptr, first), (address, second)] u
      (Returned registers live m sp low 0x6000 0x5000 ok
        (pushStatus (Script.castToBool second) ok))

/-- The two linked Go engines and the two linked Core verifiers all
return the same verdict on the supplied pair of scripts. -/
def FourRuns (i count : Nat) (sig pk first second : List UInt8) (ok : Bool) : Prop :=
  Runs i count sig pk ok ∧ CoreRV64 sig pk first second ok ∧ CoreX86 sig pk first second ok

/-- For a selected spend with one nonempty data push per script and
flags clear, each binary returns the independent Script verdict,
which equals the truth of the locking payload. -/
theorem agree_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      FourRuns i tx.body.inputs.val.length (first :: rest) (op :: tail)
        left.data token.data (Script.scriptCheck .none coins i tx) := by
  obtain ⟨truth, go⟩ := agree fit ordered selected spent sig pk unlock nonempty limit lock pos bound
  exact ⟨truth, go,
    RV64.VerifySplitFixture.agrees ordered selected spent sig pk unlock nonempty limit
      lock pos bound,
    X86.Verify.SequencePool.Split.agrees ordered selected spent sig pk unlock nonempty limit
      lock pos bound⟩

/-- Membership in a block within the weight limit supplies the count
bound for all four returns and agreement on the locking payload. -/
theorem agree_four_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      FourRuns i tx.body.inputs.val.length (first :: rest) (op :: tail)
        left.data token.data (Script.scriptCheck .none coins i tx) :=
  agree_four (SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    unlock nonempty limit lock pos bound

end BtcLean.Impl.ISA.Spend.SplitFixture
