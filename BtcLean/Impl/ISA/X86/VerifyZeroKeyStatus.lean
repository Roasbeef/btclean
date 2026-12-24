import BtcLean.Impl.ISA.X86.VerifyZeroKeyPublic

/-!
  # The three error codes of an empty key in linked Core

  Core reports the first failed check. The commitment is tested before
  the signature encoding, and the encoding before the key is parsed.

  Checked claims:
  * A mismatching commitment stores 11, for every signature and flag set.
  * DERSIG with a nonempty malformed signature stores 23.
  * A matching commitment with a permitted encoding stores 2.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open VerifyWitness (sp)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature : Script.Token}

/-- The empty key does not hash to the commitment. The public return
stores the EQUALVERIFY error. -/
theorem existsZeroKeyMismatch_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 [] ≠ hash) :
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
        xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 11 := by
  intro raw empty caller sig lock
  obtain ⟨loaded, reject, origin, target, u, xc, reached, outcome, pc, tls, regs, zero, status⟩ :=
    existsZeroKeyReturn_of_weight flags weight member ordered selected spent seq pk size
  refine ⟨loaded, reject, origin, target, u, xc, reached, outcome, pc, tls, regs, zero,
    status.trans ?_⟩
  rw [zeroKeyStatus, ite_eq_right wrong]
  rfl

/-- The commitment matches, DERSIG is set and the nonempty signature is
malformed. The public return stores the DER error. -/
theorem existsZeroKeyDer_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (enabled : flags.derSig = true) (nonempty : signature.data ≠ [])
    (malformed : Script.isValidSignatureEncoding signature.data = false) :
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
        xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 23 := by
  intro raw empty caller sig lock
  obtain ⟨loaded, reject, origin, target, u, xc, reached, outcome, pc, tls, regs, zero, status⟩ :=
    existsZeroKeyReturn_of_weight flags weight member ordered selected spent seq pk size
  refine ⟨loaded, reject, origin, target, u, xc, reached, outcome, pc, tls, regs, zero,
    status.trans ?_⟩
  have bad : Script.Interpreter.checkSignatureEncoding flags signature.data = .error .sigDer := by
    rw [Script.Interpreter.checkSignatureEncoding, ite_eq_left (by
      simp [enabled, nonempty, malformed])]
  rw [zeroKeyStatus, ite_eq_left same, ite_eq_left bad]
  rfl

/-- The commitment matches and the signature encoding is permitted. The
checker rejects the empty key and the public return stores the false
result error. -/
theorem existsZeroKeyFalse_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (permitted : Script.Interpreter.checkSignatureEncoding flags signature.data = .ok ()) :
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
        xc.regs 0 = 0 ∧ (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 2 := by
  intro raw empty caller sig lock
  obtain ⟨loaded, reject, origin, target, u, xc, reached, outcome, pc, tls, regs, zero, status⟩ :=
    existsZeroKeyReturn_of_weight flags weight member ordered selected spent seq pk size
  refine ⟨loaded, reject, origin, target, u, xc, reached, outcome, pc, tls, regs, zero,
    status.trans ?_⟩
  rw [zeroKeyStatus, ite_eq_left same, ite_eq_right (by rw [permitted]; exact nofun)]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
