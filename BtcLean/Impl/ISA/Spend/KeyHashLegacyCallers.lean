import BtcLean.Impl.ISA.RV64.VerifyLegacyLoader
import BtcLean.Impl.ISA.X86.VerifyLegacyLoader
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # Two Core entry images for the same legacy spend

  The locking and unlocking objects have their own storage in each
  process. The two loaders give priority to their own method words.
  They agree on the selected checker data and on the complete
  transaction read through the pointer after the first word.

  Checked claims:
  * Both callers read the original scripts, index, amount and body.
  * Each virtual table selects its own linked ECDSA method.
  * Block weight and two unlocking pushes suffice for P2PKH.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashLegacyCallers

open BtcLean.Impl.Btcd.RiscV (readLE)
open Core.Legacy (image)
open Core.Legacy.Loader (Reads)
open RV64.VerifySequenceFixture (regs)
open X86.Verify.SequencePool (registers)
open EvalImages

/-- Both concrete callers read the original legacy arguments and their
respective linked methods from their own entry registers. -/
def Both (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) : Prop :=
  let fallback := image tx.body i coin
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let rv := RV64.VerifySplitFixture.memoryWith fallback sig pk
  let x := X86.Verify.SequencePool.Split.memoryWith fallback sig pk
  Reads rv tx i input coin (regs 10) (regs 11) (regs 14) ∧
    Reads x tx i input coin (registers 7) (registers 6) (registers 8) ∧
    readLE rv (readLE rv (regs 14) 8) 8 = coreRV64CheckECDSASignatureBase ∧
    readLE x (readLE x (registers 8) 8) 8 = coreAMD64CheckECDSASignatureBase

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}

/-- A selected bounded transaction and scripts that fit the caller
buffers supply both Core images, including the two method reads. -/
theorem both (limits : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (short : input.scriptSig.code.val.length ≤ 3840)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    Both tx i input coin := by
  have rv := RV64.VerifySplitFixture.legacyEntry (fallback := image tx.body i coin) short small
  have x := X86.Verify.SequencePool.Split.legacyEntry (fallback := image tx.body i coin) short small
  refine ⟨rv.reads limits selected, x.reads limits selected, ?_, ?_⟩
  · rw [rv.table]
    exact rv.method
  rw [x.table]
  exact x.method

/-- In a block within the weight limit, every selected two-push input
and P2PKH spent output fit both callers for any key and signature bytes. -/
theorem both_of_weight {b : Block} {signature key : Script.Token} {hash : List UInt8}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Both tx i input coin :=
  both (TxLimits.of_weight weight member) selected (unlock.pairLength.trans (by decide))
    (by rw [lock, keyHashLength size]; decide)

end BtcLean.Impl.ISA.Spend.KeyHashLegacyCallers
