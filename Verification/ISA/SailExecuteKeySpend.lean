import SailExecuteKeyClient
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierTransaction

/-!
  # Selecting a P2PKH spend in the paired RV64 caller

  Use the verifier memory with its complete transaction and the actual
  selected scriptSig and scriptPubKey. Membership in a block within its
  weight limit supplies transaction and vector bounds.

  Checked claims:
  * The handler state retains the original transaction and both scripts.
  * Each selected input reaches that state with the same witnesses in
    the checked client and the paired Sail execution. This claim stops
    before the hash service and does not require a signature verdict.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live)
open PushFixture (ram)
open Spend (PushSequence keyHashLength)
open EngineWitness.KeyHash (verifierInstalled verifierFits verifierMemory transactionKept)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}
  {body : TxBody} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- The selected spend supplies the transaction, the two programs
and the actual handler state of the checked and paired executions. -/
structure Selected (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (w : State) : Prop where
  /-- The scriptSig comes from the selected input. -/
  inputAt : tx.body.inputs.val[i]? = some input
  /-- The locking script comes from the corresponding spent coin. -/
  spentAt : coins[i]? = some coin
  /-- The checked client runs from the same transaction and selected input. -/
  paired : Paired (verifierMemory tx.body i input input.scriptSig.code.val h)
    i input.scriptSig.code.val h signature key w
  /-- The pinned handler bytes and access rights survive the dispatch. -/
  handler : NewEngine.Loaded live old w.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
    (TextAccess ram btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
  /-- The handler retains every row of the original stripped body. -/
  body : Spend.TxFixture.BodyAt w.mem 0x2000 i tx.body
  /-- The unlocking script bytes are still those of the selected input. -/
  unlocking : ∀ j (hj : j < input.scriptSig.code.val.length),
    w.mem (0xc000 + word j) = input.scriptSig.code.val[j].toBitVec
  /-- The locking script bytes are still those of the selected coin. -/
  locking : ∀ j (hj : j < coin.output.scriptPubKey.code.val.length),
    w.mem (0x9000 + word j) = coin.output.scriptPubKey.code.val[j].toBitVec

/-- The original checked P2PKH caller reaches the same handler
state and thus retains the same transaction and script bytes. -/
theorem Selected.client (result : Selected tx coins i input coin h signature key w) :
    EngineWitness.KeyHash.HashRunAt (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key w :=
  result.paired.client

/-- A selected input with a bounded transaction, two pushes and the
P2PKH locking script reaches the paired OP_HASH160 call. -/
theorem selected (bounds : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ∃ w, Selected tx coins i input coin h signature key w := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, _⟩ := verifierInstalled valid fit unlock size input
  obtain ⟨w, path⟩ := run valid fit unlock size installed
  obtain ⟨_, _, _, _, ⟨_, _, post⟩, _⟩ := id path
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have kept := post.kept
  have body := Spend.TxFixture.bodyAt bounds selected rfl small bound verifierFits
    (transactionKept kept)
  have code := path.client.handler
    (EngineWitness.DigestLayout.codeIn installed 35 rfl (by decide +kernel))
  refine ⟨w, selected, spent, path, code, body, ?_, ?_⟩
  · intro j hj
    have held : Span live 0xc000 10000 := EngineWitness.high (by decide) (by decide)
    have eq := kept.byte held (EngineWitness.separate (by decide) (by decide) (by decide))
      (hj.trans_le small)
    exact eq.trans (Spend.SplitFixture.unlockingIn installed _ hj)
  rw [pk]
  intro j hj
  have held : Span live 0x9000 25 := EngineWitness.high (by decide) (by decide)
  have eq := kept.byte held (EngineWitness.separate (by decide) (by decide) (by decide))
    (hj.trans_eq (keyHashLength size))
  exact eq.trans (Spend.SplitFixture.lockingIn installed _ hj)

/-- Block weight supplies all transaction bounds for the paired
OP_HASH160 call on the selected input and spent output. -/
theorem selected_of_weight {b : BtcLean.Block}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (index : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ∃ w, Selected tx coins i input coin h signature key w :=
  selected (Spend.TxLimits.of_weight weight member) index spent unlock pk size

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Selected.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.selected
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.selected_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
