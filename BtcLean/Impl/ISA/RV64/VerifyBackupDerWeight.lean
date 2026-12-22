import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingThrough
import BtcLean.Impl.ISA.RV64.VerifyBackupDerReturned
import BtcLean.Impl.ISA.RV64.VerifyBackupDerRule

/-!
  # Returning SIG_DER for the selected RV64 P2PKH input

  With the right key and a non-strict body, DERSIG forces rejection
  before the virtual signature checker. The same bytes and selector
  drive the Script rule and the original linked caller through RET.

  Checked claims:
  * Every admitted response reaches a checked return with zero and SIG_DER.
  * The public verdict agrees with Script for the selected input.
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

open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {signature key : Script.Token} {block : BtcLean.Block}

open BtcLean.Secp256k1

/-- The actual matching execution reaches SIG_DER and returns the given
verdict with the same arguments, flags and checker for every reply. -/
def RejectsEncoding (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (verdict : Bool) : Prop :=
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ ptr address array fresh s t,
    HashEntry flags sig hash signature key ptr address array fresh s t ∧
    EncodingThrough flags sig hash signature key ptr address array fresh s t
      (fun _ _ v call site failed =>
      readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
      SavedPair flags v.mem signature.data key.data ∧
      WitnessView permissions v.mem (s.regs 18) empty ∧
      Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
      (readLE v.mem (r 14 + 20) 4).toNat = i ∧
      KeyHash.Bip66.Rejected flags hash signature.data key.data ptr address array
        call.regs site failed ∧
      ∃ out result, DerExit flags hash signature.data key.data ptr address array s failed out ∧
        DerReturned flags signature.data key.data ptr address array out result ∧
        (result.regs 10 != 0) = verdict)

/-- When DERSIG rejects a non-strict body under a matching key, every
linked path returns zero and reports the independent Script verdict. -/
theorem rejectEncoding_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash)
    (onFlag : flags.derSig = true) (invalid : Der.isStrict signature.data.dropLast = false) :
    Script.scriptCheck flags coins i tx = false ∧
      RejectsEncoding flags tx i input coin hash signature key
        (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have reject := scriptFailsEncoding flags ordered selected spent seq lock size onFlag invalid
  have ne : signature.data ≠ [] := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  have denied := (encodingFails flags ne).mpr ⟨onFlag, invalid⟩
  obtain ⟨loaded, ptr, address, array, fresh, s, t, entry, path⟩ :=
    encoding_of_weight flags weight member selected seq lock size eq
  refine ⟨reject, loaded, ptr, address, array, fresh, s, t, entry, ?_⟩
  apply path.extend
  rintro out w z first site failed _ pub _ reached decision
    ⟨_, _, bits, bit, copy, view, read, index⟩
  rw [EncodingResult, denied, ite_eq_right (by decide)] at decision
  obtain ⟨invoked, same, _⟩ := reached.preserved (seq.bounds signature (by simp)).2
  obtain ⟨back, fail⟩ := entry.derExit size seq pub invoked same decision
  obtain ⟨result, returned⟩ := fail.finish size
  refine ⟨bits, bit, copy, view, read, index, decision, back, result, fail, returned, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, no, _⟩ := returned
  rw [no, reject]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
