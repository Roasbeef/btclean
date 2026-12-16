import BtcLean.Impl.ISA.Spend.KeyHashGoResult

/-!
  # Two public btcd verdicts without parser or method assumptions

  The two nonempty pushes determine the payloads. The first
  has a final byte, so a signing call always has a method if the
  key and signature parsers succeed.

  Checked claims:
  * All matched inputs in this family yield the independent Script verdict on both btcd targets.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open RV64.EngineWitness (old live window)

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}

set_option maxRecDepth 65536

/-- The final signature byte supplies the method on the signing
paths. The actual Go parser exit is included even if no digest is
requested. Both concrete callers resume with the indicated nil test. -/
def MatchedGo (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  ∃ method, signature.data.getLast? = some method ∧
    BothGo tx i input hash signature key method verdict ∧
    ∃ rv x, GoResult tx i input hash signature key method verdict rv x ∧
      rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧
      (rv.regs 10 == 0) = verdict ∧ (x.regs 0 == 0) = verdict

/-- Both public btcd calls return the independent clear-flags
Script verdict on a matching commitment with two complete nonempty
pushes, including every hash byte and either parser failure. -/
theorem agree_matched_go_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    MatchedGo tx i input hash signature key (scriptCheck .none coins i tx) := by
  have ne : signature.data ≠ [] := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  have last := List.getLast?_eq_some_getLast ne
  have run := bothGo_of_weight weight member ordered selected spent seq pk size same last
  obtain ⟨rv, x, returns⟩ := run.witness
  have pc : x.pc = 0x5000 := by
    have result := returns.xGo
    dsimp only at result
    split at result <;> exact result.1
  exact ⟨_, last, run, rv, x, returns, returns.rvGo.1, pc, returns.nil⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
