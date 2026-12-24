import BtcLean.Impl.ISA.X86.VerifyZeroKeyOutcome
import BtcLean.Impl.ISA.X86.VerifyZeroKeyPrefix
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight
import BtcLean.Impl.ISA.Spend.KeyHashZeroKey

/-!
  # P2PKH spends with an empty public key in linked Core

  The spending script pushes a signature and an empty key. Script
  rejects every such input. The linked x86-64 VerifyScript returns the
  same verdict for each response of its allocator, hash and comparison
  services, and stores the error that Script reports.

  Checked claims:
  * A mismatching commitment returns false with status 11.
  * A matching one returns status 23 for a bad encoding and 2 otherwise.
  * The selected input and both scripts are loaded for the actual call.
  * Each branch has a complete execution to the public return address.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open VerifyWitness (sp)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature : Script.Token}

/-- Loading a signature push and an empty key installs the selected
input, amount, checker, witness and both scripts. -/
theorem loadedZeroKey_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) : LoadedPair flags tx i input coin := by
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  obtain ⟨_, push⟩ := seq
  have entry := flagMemory.entry (image tx.body i coin) (tx.inputWitness i).isEmpty
    flags (push.length.trans (by decide)) small
  exact ⟨entry, entry.reads (Spend.TxLimits.of_weight weight member) selected⟩

/-- The final caller sees a false result, its original registers and the
status selected by the commitment and the signature encoding. -/
theorem ZeroKeyOutcome.readback [Core.CallerMemory (BitVec 64)] {flags : Script.Flags}
    {signature : List UInt8} {origin target u xc : State}
    (outcome : ZeroKeyOutcome flags hash signature origin target u xc) :
    xc.pc = 0x5000 ∧ xc.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) xc.regs ∧
      xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 =
        (zeroKeyStatus flags hash signature).truncate 32 := by
  have nz : flagRegisters flags 9 ≠ 0 := by
    change (0x4000 : BitVec 64) ≠ 0
    decide
  obtain ⟨_, ⟨pc, tls, regs, zero, status, _⟩, _⟩ := outcome
  exact ⟨pc, tls, regs, zero, status nz⟩

/-- An empty public key yields a false independent verdict. The loaded
x86 caller returns on every branch for every permitted reply. -/
theorem zeroKeyReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      ZeroKeyThroughCompare flags (flagMemory raw empty sig pk) sig hash signature.data
        fun origin target u =>
          ∃ xc, ZeroKeyOutcome flags hash signature.data origin target u xc := by
  intro raw empty caller sig lock
  exact ⟨loadedZeroKey_of_weight flags weight member selected seq pk size,
    Spend.scriptCheck_keyHashZeroKey flags ordered selected spent seq.choose_spec pk size,
    verifyZeroKeyReturn raw empty flags seq pk size⟩

/-- The selected x86 caller has a concrete execution through verification
to the original return address with RAX zero and the exact error word. -/
theorem existsZeroKeyReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      ∃ origin target u xc,
        ReachedZeroKeyComparison flags (flagMemory raw empty sig pk) sig hash signature.data
          origin target u ∧
        ZeroKeyOutcome flags hash signature.data origin target u xc ∧
        xc.pc = 0x5000 ∧ xc.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) xc.regs ∧
        xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 
          (zeroKeyStatus flags hash signature.data).truncate 32 := by
  intro raw empty caller sig lock
  obtain ⟨loaded, reject, path⟩ :=
    zeroKeyReturn_of_weight flags weight member ordered selected spent seq pk size
  obtain ⟨origin, target, u, reached, xc, outcome⟩ := path.reached
  exact ⟨loaded, reject, origin, target, u, xc, reached, outcome, outcome.readback⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
