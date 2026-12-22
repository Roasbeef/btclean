import BtcLean.Impl.ISA.RV64.VerifyBackupSignedReturn
import BtcLean.Impl.ISA.RV64.VerifyBackupShapeReturn
import BtcLean.Impl.ISA.RV64.VerifyBackupDerWitness

/-!
  # The RV64 public P2PKH verdict for two nonempty pushes

  Checked claims:
  * A commitment mismatch returns error 11 before the signature gate.
  * Strict encoding failure returns error 23 before the key test.
  * Key rejection and signature failure return error 2.
  * An unexpected witness on a true stack returns error 42. Success returns zero status.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {yes : Bool} {raw : State}

/-- The public status identifies the first failed P2PKH check. -/
def pairStatus (flags : Flags) (hash signature key : List UInt8)
    (ok yes : Bool) : Word :=
  if Hash160.hash160 key ≠ hash then 11
  else if flags.derSig = true ∧ Der.isStrict signature.dropLast = false then 23
  else pushStatus ok yes

/-- Each actual result retains the loaded input and the corresponding
checked path, including the first rejection when there is one. -/
def PairOutcome (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (ok yes : Bool) (result : State) : Prop :=
  if Hash160.hash160 key.data ≠ hash then
    yes = false ∧ ReturnedMismatch flags tx i input coin hash signature key result
  else if flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false then
    yes = false ∧ ReturnedEncoding flags tx i input coin hash signature key result
  else
    (¬ Spend.HasKeyShape key.data ∧ ok = false ∧ yes = false ∧
      ReturnedShape flags tx i input coin hash signature key result) ∨
    (Spend.HasKeyShape key.data ∧
      ReturnedSigning encode compact flags tx i input coin hash signature key ok yes result)

/-- For two nonempty pushes and a P2PKH locking script, the caller
receives the independent verdict for the selected input, the exact
status of its first failing check and its restored registers. -/
theorem existsPairReturn_of_weight (flags : Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (rep : Faithful encode compact) :
    ∃ result, PairOutcome encode compact flags tx i input coin hash signature key
        (Script.scriptCheck .none coins i tx) (Script.scriptCheck flags coins i tx) result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = (if Script.scriptCheck flags coins i tx then 1 else 0) ∧
      (readLE result.mem 0x4000 4).truncate 32 =
        (pairStatus flags hash signature.data key.data
          (Script.scriptCheck .none coins i tx)
          (Script.scriptCheck flags coins i tx)).truncate 32 := by
  by_cases wrong : Hash160.hash160 key.data ≠ hash
  · obtain ⟨no, checked⟩ :=
      rejectCommitment_of_weight flags weight member ordered selected spent seq pk size wrong
    rw [no] at checked ⊢
    obtain ⟨result, path, reply⟩ := checked.witness
    rw [pairStatus, ite_eq_left wrong]
    refine ⟨result, ?_, reply⟩
    rw [PairOutcome, ite_eq_left wrong]
    exact ⟨rfl, path⟩
  have same := not_not.mp wrong
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false
  · obtain ⟨no, _, result, path, reply⟩ :=
      derReturned_of_weight flags weight member ordered selected spent seq pk size
        same bad.1 bad.2
    rw [no, pairStatus, ite_eq_right wrong, ite_eq_left bad]
    refine ⟨result, ?_, reply⟩
    rw [PairOutcome, ite_eq_right wrong, ite_eq_left bad]
    exact ⟨rfl, path⟩
  have strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true :=
    fun onFlag => Bool.eq_true_of_not_eq_false fun denied => bad ⟨onFlag, denied⟩
  rw [pairStatus, ite_eq_right wrong, ite_eq_right bad]
  by_cases good : Spend.HasKeyShape key.data
  · obtain ⟨result, path, reply⟩ :=
      signedReturn_of_weight flags valid weight member ordered selected spent seq pk size
        same strict good rep
    refine ⟨result, ?_, reply⟩
    rw [PairOutcome, ite_eq_right wrong, ite_eq_right bad]
    exact .inr ⟨good, path⟩
  obtain ⟨no, reject, result, path, reply⟩ :=
    shapeReturn_of_weight flags weight member ordered selected spent seq pk size same strict good
  rw [no, reject]
  refine ⟨result, ?_, reply⟩
  rw [PairOutcome, ite_eq_right wrong, ite_eq_right bad]
  exact .inl ⟨good, rfl, rfl, path⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
