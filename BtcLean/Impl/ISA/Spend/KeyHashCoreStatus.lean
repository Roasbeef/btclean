import BtcLean.Impl.ISA.Spend.KeyHashCoreObserved

/-!
  # Reading the verdict directly from the two Core return states

  Checked claims:
  * The selected status is zero exactly on success.
  * Both public registers and both caller-owned status words give the Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagMemory flagRegisters LegacyScratch)
open X86.Verify.SequencePool.KeyHash.Backup (LoadedPair ReachedComparison)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {encode : Point → Vector UInt8 64}
  {compact : Nat → Nat → Vector UInt8 64}

/-- On a two-push P2PKH input the selected Core error word is zero
exactly when the independent flagged verdict accepts. -/
theorem keyHashStatus_zero (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ((RV64.VerifySplitFixture.Flagged.pairStatus flags hash signature.data key.data
      (scriptCheck .none coins i tx) (scriptCheck flags coins i tx)).truncate 32 == 0) =
      scriptCheck flags coins i tx := by
  rw [RV64.VerifySplitFixture.Flagged.pairStatus,
    scriptCheck_keyHashFlags flags ordered selected spent seq pk size]
  by_cases wrong : Hash160.hash160 key.data ≠ hash
  · rw [ite_eq_left wrong, scriptCheck_keyHashReject ordered selected spent rfl pk seq size wrong]
    rfl
  rw [ite_eq_right wrong]
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false
  · rw [ite_eq_left bad, bad.1, bad.2]
    cases scriptCheck .none coins i tx <;> rfl
  rw [ite_eq_right bad]
  cases scriptCheck .none coins i tx
  · rfl
  cases (!flags.derSig || Der.isStrict signature.data.dropLast) <;>
    cases (!flags.witness || (tx.inputWitness i).isEmpty) <;> rfl

/-- Both result registers and both status words in the returned
Core machines give the same decision on this input. -/
theorem CoreKeyHashObserved.abi {w : LegacyScratch} {rc : Btcd.RiscV.State} {xc : X86.State}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (h : CoreKeyHashObserved encode compact w flags tx i input coin hash signature key size
      (scriptCheck .none coins i tx) (scriptCheck flags coins i tx) rc xc) :
    let ok := scriptCheck flags coins i tx
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  rw [h.values.1, h.values.2, ← h.status.1, h.status.2,
    keyHashStatus_zero flags ordered selected spent seq pk size]
  cases scriptCheck flags coins i tx <;> decide

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
