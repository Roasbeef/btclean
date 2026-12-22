import BtcLean.Impl.ISA.X86.VerifyNullOutcome
import BtcLean.Impl.ISA.X86.VerifyNullPrefix
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight
import BtcLean.Impl.ISA.Spend.KeyHashEmptySignature

/-!
  # The public x86-64 return for OP_0 and one pushed key

  The same selected input supplies the caller image and the independent
  scriptCheck verdict. The universal statement retains every permitted
  service response. The witness reads the return value and status from the
  final registers and memory of one such execution.

  Checked claims:
  * The installed transaction, witness and scripts are those of the selected input.
  * Every permitted path returns false with status 2 on a match or 11 on a mismatch.
  * A reached path restores the registers and returns to the original caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open VerifyWitness (sp)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {key : Script.Token}

/-- Loading a single OP_0 and a key push installs the selected input, amount,
checker, witness and both scripts. -/
theorem loadedNull_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) : LoadedPair flags tx i input coin := by
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  have entry := flagMemory.entry (image tx.body i coin) (tx.inputWitness i).isEmpty
    flags (seq.length.trans (by decide)) small
  exact ⟨entry, entry.reads (Spend.TxLimits.of_weight weight member) selected⟩

/-- The final caller sees a false result, its original registers and the
status selected by the public key hash comparison. -/
theorem NullOutcome.readback [Core.CallerMemory (BitVec 64)] {flags : Script.Flags}
    {key : List UInt8} {origin target u xc : State}
    (outcome : NullOutcome flags hash key origin target u xc) :
    xc.pc = 0x5000 ∧ xc.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) xc.regs ∧
      xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 =
        (if Hash160.hash160 key = hash then 2 else 11 : BitVec 32) := by
  have nz : flagRegisters flags 9 ≠ 0 := by
    change (0x4000 : BitVec 64) ≠ 0
    decide
  obtain ⟨_, _, _, _, _, ⟨pc, tls, regs, zero, status, _⟩, _⟩ := outcome
  refine ⟨pc, tls, regs, zero, (status nz).trans ?_⟩
  split <;> rfl

/-- An OP_0 signature and one pushed key yield a false independent verdict.
The loaded x86 caller returns on both branches for every permitted reply. -/
theorem nullReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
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
  exact ⟨loadedNull_of_weight flags weight member selected seq pk size,
    Spend.scriptCheck_keyHashEmptySignature flags ordered selected spent seq pk size,
    verifyNullReturn raw empty flags seq pk size⟩

/-- The selected x86 caller has a concrete execution through verification
to the original return address with RAX zero and the exact error word. -/
theorem existsNullReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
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
    nullReturn_of_weight flags weight member ordered selected spent seq pk size
  obtain ⟨origin, target, u, reached, xc, outcome⟩ := path.reached
  exact ⟨loaded, origin, target, u, xc, reached, outcome, outcome.readback⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
