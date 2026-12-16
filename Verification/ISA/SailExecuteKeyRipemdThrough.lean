import SailExecuteKeyRipemdResult

/-!
  # Obtaining the key digest from every method scratch choice

  The admitted SHA-256 response controls the paired copy. Each
  RIPEMD-160 method uses a separate scratch assignment and its
  actual method return. Carry the complete result to a continuation
  on the reached publication and Step states.

  Checked claims:
  * Every permitted SHA-256 reply and every pair of method scratch
    assignments lead to the selected caller with its key digest.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open Spend (PushSequence)
open EngineWitness.KeyHash (ShaReturned verifierMemory shaReply WriteAt AfterWrite writeReply
  SumAt sumReply)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {t u w back : State} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- The paired Sum call follows the Write response on the selected
caller and reaches its actual buffered receiver and output slice. -/
def SumReached (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (second : Memory) (u w v s : State) : Prop :=
  writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
    Summing key v s ∧ SumAt m sig signature key u v s ∧
    Span ram.readable (s.regs 10) 104 ∧ Span ram.writable (s.regs 11) 20

/-- The checked Write request admits a response on any scratch.
The return leads to the measured Sum request using that response. -/
theorem sumReached (write : WriteAt m sig signature key u back t w)
    (heap : Memory) : ∃ v s, SumReached m sig signature key heap u w v s := by
  obtain ⟨v, yes, answer⟩ := write.finish heap
  obtain ⟨s, enter⟩ := toSum answer
  refine ⟨v, s, yes, answer, enter, enter.client answer, ?_, ?_⟩
  · rw [enter.call.ctx]
    exact below (by decide)
  rw [enter.call.dest]
  exact EngineWitness.writable (by decide) (by decide)

/-- The selected SHA request admits every private scratch, and
every permissible reply leads through Write and Sum to the
continuation after all checked returns. -/
def ThroughDigest (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (next : State → State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig h
  ∃ u, ShaSelected tx coins i input coin h signature key u ∧
    (∀ first, ∃ back, shaReply first u = some back ∧ ShaReturned u back) ∧
    ∀ back, ShaReturned u back →
      ∃ t w, WriteSelected tx coins i input coin h signature key u back t w ∧
        ∀ second, ∃ v s, SumReached m sig signature key second u w v s ∧
          ∀ third, ∃ out c z, sumReply third s = some out ∧
            DigestResult tx coins i input coin h signature key u s out c z ∧ next c z

/-- A weight-bounded selected spend resumes Step after publishing
the digest, including every admitted SHA-256 response and every
assignment of the Write and Sum scratch memories. -/
theorem digest_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    ThroughDigest tx coins i input coin h signature key (fun _ _ => True) := by
  obtain ⟨u, start, possible, writes⟩ :=
    write_of_weight weight member selected spent unlock pk size
  refine ⟨u, start, possible, ?_⟩
  intro back answer
  obtain ⟨t, w, write⟩ := writes back answer
  refine ⟨t, w, write, ?_⟩
  intro second
  obtain ⟨v, s, enter⟩ := sumReached write.2.2.1 second
  refine ⟨v, s, enter, ?_⟩
  intro third
  have call := enter.2.2.2.1
  obtain ⟨out, yes, reply⟩ := call.finish third
  obtain ⟨c, z, result⟩ := write.publish (Spend.TxLimits.of_weight weight member)
    unlock size enter.2.1 call reply
  exact ⟨out, c, z, yes, result, trivial⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.sumReached
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.digest_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
