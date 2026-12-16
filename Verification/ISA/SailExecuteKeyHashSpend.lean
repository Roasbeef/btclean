import SailExecuteKeyHashAt

/-!
  # The selected spend at the paired scriptcrypto.Hash160 entry

  After dispatch the caller pops the duplicated key and receives the
  fresh array. The constructor state and the complete transaction
  survive up to the first instruction of the hash helper.

  Checked claims:
  * Any selected two-push P2PKH input within the block weight limit
    reaches the pinned Hash160 helper.
  * The actual slice registers and bytes name the second push. The
    twenty-byte result object is still zero.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Spend (PushSequence keyHashLength)
open EngineWitness.KeyHash (FromConstructor HashAt verifierInstalled
  verifierFits verifierMemory transactionKept)
open Tokenizer (sliceCapacity sliceBase)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}
  {body : TxBody} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- A single checked and paired invocation runs from the selected
caller through the pop and allocation to the hash helper. -/
def HashSelected (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (t : State) : Prop :=
  let sig := input.scriptSig.code.val
  let initial := verifierMemory tx.body i input sig h
  ∃ s w, Selected tx coins i input coin h signature key s ∧
    Invoked initial i sig h signature key s w t ∧
    HashAt initial i sig h signature key t ∧ FromConstructor initial i sig h t.mem ∧
    Spend.TxFixture.BodyAt t.mem 0x2000 i tx.body

/-- The helper starts at the pinned address with the measured
return link and the actual bytes of the second unlocking push.
Each byte of the fresh 20-byte result object is zero. -/
theorem HashSelected.arguments (path : HashSelected tx coins i input coin h signature key t) :
    let sig := input.scriptSig.code.val
    t.pc = btcdRV64Hash160Base ∧ t.regs 1 = btcdRV64OpcodeHash160Base + 94 ∧
    t.regs 10 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    t.regs 11 = word key.data.length ∧
    t.regs 12 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    (∀ j (hj : j < key.data.length), t.mem (t.regs 10 + word j) = key.data[j].toBitVec) ∧
    readLE t.mem (t.regs 2 + 104) 8 = EngineWitness.window 4 ∧
    ∀ j : Nat, j < 20 → t.mem (EngineWitness.window 4 + word j) = 0 := by
  obtain ⟨_, _, _, invoked, client, _⟩ := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, payload⟩ := client
  have call := invoked.call
  exact ⟨call.pc, call.link, call.ptr, call.len, call.cap, payload, call.saved, call.zeroed⟩

/-- A paired handler entry in verifier memory supplies the same
selected transaction at the call to scriptcrypto.Hash160. -/
theorem Selected.invoke (start : Selected tx coins i input coin h signature key s)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ t, HashSelected tx coins i input coin h signature key t := by
  have valid := (List.getElem?_eq_some_iff.mp start.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, _⟩ := verifierInstalled valid fit unlock size input
  obtain ⟨w, req⟩ := start.paired.allocate start.handler
    (EngineWitness.DigestLayout.guardIn installed)
  obtain ⟨t, invoked⟩ := req.invoke installed
  have client := invoked.client unlock installed
  have kept := transactionKept client.2.1
  have body := Spend.TxFixture.bodyAt bounds start.inputAt rfl (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits kept
  exact ⟨t, s, w, start, invoked, client, invoked.constructorKept, body⟩

/-- Every selected two-push P2PKH input within the block weight
limit reaches the paired helper with its own transaction and key. -/
theorem hash_of_weight {b : BtcLean.Block}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (index : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ∃ t, HashSelected tx coins i input coin h signature key t := by
  obtain ⟨s, start⟩ := selected_of_weight weight member index spent unlock pk size
  exact start.invoke (Spend.TxLimits.of_weight weight member) unlock size

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.HashSelected.arguments
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Selected.invoke
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.hash_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
