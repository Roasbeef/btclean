import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingWitness
import BtcLean.Impl.ISA.RV64.VerifyBackupDerWeight

/-!
  # A selected RV64 return witness for malformed signatures

  Retain the installed checker, actual helper invocation and both
  destructors. The branch and the original caller must agree about
  the flag word, signature, witness and input index.

  Checked claims:
  * The reached RET restores the original verifier caller at 0x6200.
  * The reached result register is zero and the status word is SIG_DER.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

variable {signature key : Script.Token} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}

/-- A single selected-input execution from the installed caller through
the failed CHECKSIG operation and both linked returns. -/
def ReturnedEncoding (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (result : State) : Prop :=
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ ptr address array fresh s t rawDigest w v call site failed out,
    HashEntry flags sig hash signature key ptr address array fresh s t ∧
    ReachedEncoding flags sig hash signature key ptr address array fresh
      s t rawDigest w v call site failed ∧
    readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
    SavedPair flags v.mem signature.data key.data ∧
    WitnessView permissions v.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
    (readLE v.mem (r 14 + 20) 4).toNat = i ∧
    KeyHash.Bip66.Rejected flags hash signature.data key.data ptr address array
      call.regs site failed ∧
    DerExit flags hash signature.data key.data ptr address array s failed out ∧
    DerReturned flags signature.data key.data ptr address array out result

/-- The universal failure proof has a concrete path to the caller with
a zero verdict and the SIG_DER status at the original address. -/
theorem RejectsEncoding.witness
    (h : RejectsEncoding flags tx i input coin hash signature key false) :
    ∃ result, ReturnedEncoding flags tx i input coin hash signature key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 23 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨load, ptr, address, array, fresh, s, t, entry, path⟩ := h
  obtain ⟨rawDigest, w, v, first, site, failed, seen, bits, bit, copy, witness, body, index,
    bad, out, result, returned, last, _⟩ := path.witness
  refine ⟨result, ⟨load, ptr, address, array, fresh, s, t, rawDigest, w, v, first, site, failed,
    out, entry, seen, bits, bit, copy, witness, body, index, bad, returned, last⟩, ?_⟩
  obtain ⟨_, _, _, _, _, pc, restored, no, status, _⟩ := last
  exact ⟨pc, restored, no, status⟩

open BtcLean.Secp256k1

variable {coins : List Coin} {block : BtcLean.Block}

/-- The selected malformed signature forces rejection for every admitted
reply and has a concrete execution through the original caller's RET. -/
theorem derReturned_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash)
    (onFlag : flags.derSig = true) (invalid : Der.isStrict signature.data.dropLast = false) :
    Script.scriptCheck flags coins i tx = false ∧
      RejectsEncoding flags tx i input coin hash signature key
        (Script.scriptCheck flags coins i tx) ∧
      ∃ result, ReturnedEncoding flags tx i input coin hash signature key result ∧
        result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
        result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 23 := by
  obtain ⟨reject, checked⟩ := rejectEncoding_of_weight flags weight member ordered selected spent
    seq lock size eq onFlag invalid
  refine ⟨reject, checked, ?_⟩
  rw [reject] at checked
  exact checked.witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
