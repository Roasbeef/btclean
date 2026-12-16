import SailExecuteKeyRipemdStep

/-!
  # One connected return from Sum through the charged caller

  The SHA-256 request identifies the original opcode dispatch. Its
  saved Step link remains protected through the permitted service
  writes and the publication of the key digest.

  Checked claims:
  * Every Sum response reaches both paired helper returns, digest
    publication and the three paired caller returns.
  * The same handler dispatch and the original transaction witness
    the state at Step.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory verifierInstalled AfterWrite SumAt AfterSum AfterRipemd
  AfterHash HashKept)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {s t u v w back out : State}
  {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- The observed Sum response reaches the published digest and Step
through the original paired invocation and its five returns. -/
structure DigestResult (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (u s out c z : State) : Prop where
  /-- The actual Sum response has the buffered key digest. -/
  sum : AfterSum (verifierMemory tx.body i input input.scriptSig.code.val h)
    input.scriptSig.code.val signature key u s out
  /-- Each linked wrapper returns to the next state. The last return
  supplies the same bytes that are published on the stack. -/
  wrappers :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    ∃ a b, AfterRipemd m sig signature key out a ∧
      PairedReturn ram btcdRV64Ripemd160Base btcdRV64Ripemd160 out (· = a) ∧
      AfterHash m sig signature key a b ∧
      PairedReturn ram btcdRV64Hash160Base btcdRV64Hash160 a (· = b) ∧
      Published m sig signature key b c
  /-- The original charged invocation supplies the protected saved
  link used by the paired epilogues, through this same SHA call. -/
  caller :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    ∃ q r t, Invoked m i sig h signature key q r t ∧ ShaInvoke sig signature key t u ∧
      HashKept q.mem z.mem ∧ Resumed tx coins i input coin h signature key q c z

/-- For every admitted Sum continuation, all five checked returns
lead from that exact response to Step with the computed key digest. -/
theorem WriteSelected.publish (path : WriteSelected tx coins i input coin h signature key
    u back t w)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20)
    (finished : AfterWrite (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val signature key u w v)
    (enter : SumAt (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val signature key u v s)
    (sum : AfterSum (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val signature key u s out) :
    ∃ c z, DigestResult tx coins i input coin h signature key u s out c z := by
  have sha := path.1.1
  obtain ⟨q, req, helper, start, invoke, step, kept⟩ := sha.origin
  obtain ⟨_, _, _, reached, _⟩ := sha
  have valid := (List.getElem?_eq_some_iff.mp start.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, _⟩ := verifierInstalled valid fit unlock size input
  have write := path.2.2.1
  obtain ⟨a, left, first⟩ := ripemdReturn sum enter (sum.links reached write finished enter)
  obtain ⟨b, right, second⟩ := hashReturn left
    (EngineWitness.DigestLayout.codeIn installed 35 rfl (by decide +kernel))
  obtain ⟨c, placed⟩ :=
    KeyFixture.publish right (EngineWitness.DigestLayout.setupIn installed).1
  have held := kept.trans (placed.place.higher write finished enter sum left right)
  obtain ⟨z, endState⟩ := start.resume bounds unlock size held placed
  have same := endState.exits.client.2.2.2.2.2.2
  exact ⟨c, z, sum, ⟨a, b, left, first, right, second, placed⟩,
    q, req, helper, invoke, step, same.symm ▸ held, endState⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.WriteSelected.publish

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
