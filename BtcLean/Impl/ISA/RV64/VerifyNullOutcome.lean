import BtcLean.Impl.ISA.RV64.VerifyNullCheckWitness

/-!
  # The public RV64 return for an empty P2PKH signature

  Checked claims:
  * Both paths restore the caller and return zero in a0.
  * The script error is 2 for a matching key and 11 for a mismatch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {result : State} {hash : List UInt8} {flags : Flags}
variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {key : Script.Token} {block : BtcLean.Block}

/-- The same selected caller returns after either the comparison or
CHECKSIG. Each case also carries the result for all permitted replies. -/
def NullOutcome (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (key : Script.Token) (result : State) : Prop :=
  if Hash160.hash160 key.data = hash then
    NullRejectsSignature flags tx i input coin hash key false ∧
      NullReturnedSignature flags tx i input coin hash key result
  else
    NullRejectsCommitment flags tx i input coin hash key false ∧
      NullReturnedMismatch flags tx i input coin hash key result

/-- The selected caller reaches the final RET with a false verdict and
the original registers restored. The status distinguishes a failed
CHECKSIG from the earlier key hash mismatch. -/
theorem existsNullReturn_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ result, NullOutcome flags tx i input coin hash key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 =
        (if Hash160.hash160 key.data = hash then 2 else 11 : BitVec 32) := by
  by_cases matched : Hash160.hash160 key.data = hash
  · obtain ⟨verdict, all⟩ :=
      nullRejectSignature_of_weight flags weight member ordered selected spent seq lock size matched
    rw [verdict] at all
    obtain ⟨result, run, registers, frame, no, status⟩ := all.witness
    refine ⟨result, ?_, registers, frame, no, ?_⟩
    · rw [NullOutcome, ite_eq_left matched]
      exact ⟨all, run⟩
    rw [ite_eq_left matched]
    exact status
  obtain ⟨verdict, all⟩ :=
    nullRejectCommitment_of_weight flags weight member ordered selected spent seq lock size matched
  rw [verdict] at all
  obtain ⟨result, run, registers, frame, no, status⟩ := all.witness
  refine ⟨result, ?_, registers, frame, no, ?_⟩
  · rw [NullOutcome, ite_eq_right matched]
    exact ⟨all, run⟩
  rw [ite_eq_right matched]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
