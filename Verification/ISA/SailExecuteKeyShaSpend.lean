import SailExecuteKeyShaCall

/-!
  # The paired SHA request in verifier memory

  The SHA service reads the same second scriptSig push as the
  interpreter. Establish the ordinary RAM span from the paired
  DUP item before passing the request to the existing service.

  Checked claims:
  * The same transaction, both caller paths and the complete source
    slice reach the pinned Sum256 request.
  * The service request includes access to its actual bytes in
    ordinary RAM, with the original output and scratch ranges.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram ordinary)
open Spend (PushSequence)
open EngineWitness.KeyHash (ShaAt ShaRequest verifierMemory verifierInstalled)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig pk h : List UInt8} {signature key : Script.Token}
  {s t u w : State} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- The selected caller reaches the checked primitive request in
the paired instruction trace with ordinary RAM for the input. -/
def ShaSelected (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (u : State) : Prop :=
  let sig := input.scriptSig.code.val
  let initial := verifierMemory tx.body i input sig h
  ∃ t, HashSelected tx coins i input coin h signature key t ∧
    ShaInvoke sig signature key t u ∧ ShaAt initial i sig h signature key u ∧
    ShaRequest u ∧ Span ram.readable (u.regs 10) (u.regs 11).toNat

/-- The popped key's slot establishes ordinary RAM access for the
actual pointer and length at the SHA-256 service call. -/
theorem ShaInvoke.readable (sha : ShaInvoke sig signature key t u)
    (path : Invoked m i sig h signature key s w t)
    (unlock : PushSequence sig [signature, key]) :
    Span ram.readable (u.regs 10) (u.regs 11).toNat := by
  obtain ⟨_, _, _, _, checked, _⟩ := path.request.dispatch
  obtain ⟨_, _, copy, _⟩ := checked.items
  obtain ⟨pos, size⟩ := unlock.bounds key (by simp)
  rw [sha.call.ptr, sha.call.len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact (copy.2.2 pos).access

/-- The same selected spend reaches SHA-256 with its transaction
layout intact and the same input length and pointer as the caller. -/
theorem HashSelected.sha (run : HashSelected tx coins i input coin h signature key t)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ u, ShaSelected tx coins i input coin h signature key u := by
  obtain ⟨_, _, start, invoked, hash, _⟩ := id run
  have valid := (List.getElem?_eq_some_iff.mp start.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, _⟩ := verifierInstalled valid fit unlock size input
  obtain ⟨u, step⟩ := toSha hash installed
  have data := step.client hash installed
  exact ⟨u, t, run, step, data, data.request, step.readable invoked unlock⟩

/-- Every selected input in the given family reaches the SHA-256
request before relying on any primitive response. -/
theorem sha_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (index : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ∃ u, ShaSelected tx coins i input coin h signature key u := by
  obtain ⟨t, run⟩ := hash_of_weight weight member index spent unlock pk size
  exact run.sha (Spend.TxLimits.of_weight weight member) unlock size

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ShaInvoke.readable
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.HashSelected.sha
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.sha_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
