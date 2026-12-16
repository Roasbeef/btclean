import BtcLean.Impl.ISA.Spend.KeyHashMatchedGo
import BtcLean.Impl.ISA.Spend.KeyHashMismatchRV64
import BtcLean.Impl.ISA.Spend.KeyHashMismatchX86

/-!
  # Two public btcd calls for a two-push P2PKH spend

  The selected key bytes decide whether OP_EQUALVERIFY returns
  an error or reaches CHECKSIG. A mismatch needs only the script
  layout. A match additionally installs the verifier transaction.

  Checked claims:
  * Both public callers observe the clear-flags Script verdict for all key and signature bytes.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open RV64.EngineWitness (old live window)

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}

set_option maxRecDepth 65536

/-- The two returned states belong to the path selected by the
key commitment. A mismatch uses the comparison error path and
does not request a signature service. -/
def TwoPushGo (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  let count := tx.body.inputs.val.length
  let sig := input.scriptSig.code.val
  if Hash160.hash160 key.data = hash then
    ∃ method, signature.data.getLast? = some method ∧
      BothGo tx i input hash signature key method verdict ∧
      GoResult tx i input hash signature key method verdict rv x
  else
    verdict = false ∧ RVRejects i count sig hash signature key verdict ∧
      XRejects i count sig hash signature key verdict ∧
      RVMismatchExit i count sig hash signature key verdict rv ∧
      XMismatchExit i count sig hash signature key verdict x

/-- For a twenty-byte P2PKH commitment and two nonempty pushes,
both checked btcd calls resume at the caller with a nil error
exactly when the selected input passes the clear-flags Script check. -/
theorem agree_two_push_go_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let ok := scriptCheck .none coins i tx
    ∃ rv x, TwoPushGo tx i input hash signature key ok rv x ∧
      rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧
      (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok := by
  by_cases same : Hash160.hash160 key.data = hash
  · obtain ⟨method, last, runs, rv, x, ret, pc⟩ :=
      agree_matched_go_of_weight weight member ordered selected spent seq pk size same
    refine ⟨rv, x, ?_, pc⟩
    rw [TwoPushGo, ite_eq_left same]
    exact ⟨method, last, runs, ret⟩
  · have bound := SequenceFixture.count_of_weight weight member
    obtain ⟨falseCheck, rvRun⟩ := rvReject bound ordered selected spent seq pk size same
    have xRun := (xReject bound ordered selected spent seq pk size same).2
    obtain ⟨rv, r, pr, vr⟩ := rvRun.witness
    obtain ⟨x, t, px, vx⟩ := xRun.witness
    refine ⟨rv, x, ?_, pr, px, vr, vx⟩
    rw [TwoPushGo, ite_eq_right same]
    exact ⟨falseCheck, rvRun, xRun, r, t⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
