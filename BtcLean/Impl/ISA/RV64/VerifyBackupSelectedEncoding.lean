import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingResult
import BtcLean.Impl.ISA.RV64.VerifyBackupSelectedCheckSig

/-!
  # The selected RV64 input reaches the encoding decision

  Keep the call, both lookup results and the original selected input in
  one path. The additional continuation can consume either actual result
  without choosing a new CHECKSIG entry or a new allocator reply.

  Checked claims:
  * The original two pushes determine the operands on both sides of the decision.
  * The selected input reaches the strict DER return or the virtual checker.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {signature key : Script.Token} {block : BtcLean.Block}

open KeyHash (AtEncoding)

/-- The encoding step keeps the hash result, publication, CHECKSIG entry,
helper call, encoding site and reached outcome on one execution. -/
def EncodingThrough [supplied : Core.CallerMemory (BitVec 64)]
    (flags : Flags) (sig hash : List UInt8)
    (signature key : Script.Token) (ptr address array fresh : Word) (s t : State)
    (next : State → State → State → State → State → State → Prop) : Prop :=
  CheckSigThrough flags sig hash signature key ptr address array fresh s t (fun out w z =>
    ∃ first site result, AtEncoding hash signature.data key.data ptr address array z first site
        (lockingFrame flags s w) ∧
      EncodingResult flags hash signature.data key.data ptr address array first site result ∧
      next out w z first site result)

/-- Each matching spend has a checked helper path under all admitted replies.
The reached CHECKSIG handler preserves the flags and selected transaction. -/
theorem encoding_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ ptr address array fresh s t,
      HashEntry (supplied := caller) flags sig hash signature key ptr address array fresh s t ∧
      EncodingThrough (supplied := caller) flags sig hash signature key ptr address array fresh s t
        (fun _ _ v _ _ _ =>
          v.pc = EvalImages.coreRV64EvalScriptBase + 2240 ∧
          ReturnState flags signature.data key.data s v.mem ∧
          readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
          readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
          SavedPair flags v.mem signature.data key.data ∧
          WitnessView permissions v.mem (s.regs 18) empty ∧
          Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
          (readLE v.mem (r 14 + 20) 4).toNat = i) := by
  intro raw empty sig pk r caller
  obtain ⟨load, ptr, address, array, fresh, s, t, h, path⟩ :=
    checkSig_of_weight flags weight member selected seq lock size eq
  refine ⟨load, ptr, address, array, fresh, s, t, h, ?_⟩
  unfold EncodingThrough
  apply path.extend
  intro out w z done pub start prior
  obtain ⟨first, site, result, reached, decision⟩ := h.encodingResult seq size done pub start
  exact ⟨first, site, result, reached, decision, prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
