import BtcLean.Impl.ISA.X86.VerifyZeroOutcome
import BtcLean.Impl.ISA.X86.VerifyNullPublic
import BtcLean.Impl.ISA.Spend.KeyHashZeroSignature

/-!
  # The x86-64 caller return for every zero-length signature push

  The input script retains the original OP_0, PUSHDATA1, PUSHDATA2 or
  PUSHDATA4 encoding. The independent evaluator and the installed verifier
  receive the same transaction input, witness, spent output and flags.

  Checked claims:
  * Every permitted hash and comparison response leads to rejection as in scriptCheck.
  * A reached execution restores the original caller and returns zero in RAX.
  * The status word is 2 on a matching key hash and 11 on a mismatch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (readLE)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {op : UInt8} {key : Script.Token}

/-- With an empty signature push and one nonempty key, scriptCheck is
false and the installed caller reaches the rejecting return on every
permitted hash and comparison response. -/
theorem zeroReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      NullThroughCompare flags (flagMemory raw empty sig pk) sig hash key.data
        fun origin target u => ∃ xc, NullOutcome flags hash key.data origin target u xc := by
  intro raw empty caller sig lock
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  have entry := flagMemory.entry raw empty flags (seq.length.trans (by decide)) small
  refine ⟨⟨entry, entry.reads (Spend.TxLimits.of_weight weight member) selected⟩,
    Spend.scriptCheck_keyHashZeroSignature flags ordered selected spent seq pk size, ?_⟩
  obtain ⟨_, _, _, _, path⟩ := enterZeroHash raw empty flags seq size
  rw [show lock = Script.payToPubKeyHashScript hash from pk]
  exact path.verifyReturn size

/-- The selected verification has an execution returning to the original
address with restored registers, zero in RAX and status 2 if the key hash
matches or 11 otherwise. -/
theorem existsZeroReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧
    ∃ origin target u xc,
      ReachedNullComparison flags (flagMemory raw empty sig pk) sig hash key.data origin target u ∧
      NullOutcome flags hash key.data origin target u xc ∧
      xc.pc = 0x5000 ∧ xc.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) xc.regs ∧
      xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 =
        (if Hash160.hash160 key.data = hash then 2 else 11 : BitVec 32) := by
  intro raw empty caller sig lock
  obtain ⟨loaded, _, path⟩ :=
    zeroReturn_of_weight flags weight member ordered selected spent seq pk size
  obtain ⟨origin, target, u, reached, xc, outcome⟩ := path.reached
  exact ⟨loaded, origin, target, u, xc, reached, outcome, outcome.readback⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
