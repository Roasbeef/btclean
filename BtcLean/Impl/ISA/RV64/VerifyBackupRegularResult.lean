import BtcLean.Impl.ISA.RV64.VerifyBackupMethodWeight
import BtcLean.Impl.ISA.RV64.VerifyBackupWriterReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResumed
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodReplies
import BtcLean.Impl.ISA.RV64.VerifyScriptHashCall

/-!
  # The flagged RV64 checker returns the ordinary signing result

  The original helper's decision byte represents the signature check.
  The verifier still needs to test the input's witness after a true
  answer. A false signature already determines the Script verdict.

  Checked claims:
  * Every admitted parser and verifier history reaches the same handler decision.
  * The decision and this input's witness rule give the flagged Script result.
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
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

/-- Every ordinary signing path returns the parser or verifier decision from
the same loaded transaction. The input witness determines whether
the verifier may accept a true result. -/
theorem reachRegularResult_of_weight (flags : Flags) (rep : Faithful encode compact)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (good : Spend.HasKeyShape key.data)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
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
        (fun _ _ _ first site v =>
          ∃ q, MethodHash flags tx i coin hash signature.data key.data ptr address array
              first site v method q ∧
            WriterReturn tx i (Spend.LegacyInputs.keyHashScript hash signature.data size) method q
              fun x =>
            CheckerResumed hash signature.data key.data ptr address array first.regs v.regs
              (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i
                method.toUInt32) x ∧
            MethodReplies encode compact flags hash signature.data key.data
              ptr address array s first v x empty (Script.scriptCheck .none coins i tx) ∧
            ((Script.scriptCheck .none coins i tx && (!flags.witness || empty)) =
              Script.scriptCheck flags coins i tx)) := by
  intro raw empty sig lock r caller
  obtain ⟨loaded, ptr, address, array, fresh, s, t, h, path⟩ :=
    reachMethodHash_of_weight flags weight member ordered selected spent seq pk size
      same strict good
  refine ⟨loaded, ptr, address, array, fresh, s, t, h, ?_⟩
  apply path.extend
  rintro out w z first site v _ pub _ enc _ ⟨actual, q, request, _⟩
  have eq := Option.some.inj (request.last.symm.trans last)
  subst actual
  refine ⟨q, request, ?_⟩
  obtain ⟨a, b, _, _, call⟩ := request.path
  have prior := writerCall (tx := tx) (i := i) (coin := coin) (empty := empty) call
  apply writerReturn (signed := Spend.LegacyInputs.keyHashScript hash signature.data size)
    (letI := Core.Legacy.caller tx i coin; KeyHash.LegacyWriter.hashCall prior size)
    (Spend.TxLimits.of_weight weight member)
    selected regular
  intro x post
  have start := post.resume call size good (seq.bounds signature (by simp)).2
  have agrees := start.test ordered selected spent seq pk size same good request.last
  have checked := h.methodReplies rep seq pub enc request post.frame start size good agrees
    (Spend.scriptCheck_failedParse ordered selected spent seq pk size)
  refine ⟨start, checked, ?_⟩
  have allowed : (!flags.derSig || Der.isStrict signature.data.dropLast) = true := by
    cases check : flags.derSig
    · rfl
    simp [strict check]
  rw [Spend.scriptCheck_keyHashFlags flags ordered selected spent seq pk size,
    allowed, Bool.and_true]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
