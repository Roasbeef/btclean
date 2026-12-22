import BtcLean.Impl.ISA.RV64.VerifyBackupShapeResult
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodWeight
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # The unsupported key reaches the public RV64 return

  Checked claims:
  * No signature method or parser response is required on this branch.
  * The loaded input is rejected with the EVAL_FALSE status and restored caller.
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

/-- The first P2PKH hash comparison succeeded and the checker
rejects the key's shape before reaching any digest call. -/
def ReturnedShape (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Script.Token) (result : State) : Prop :=
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ ptr address array fresh s t value w z first site v final,
    HashEntry flags sig hash signature key ptr address array fresh s t ∧
    ReachedEncoding flags sig hash signature key ptr address array fresh
      s t value w z first site v ∧
    ShapeResult flags hash signature.data key.data ptr address array s first site v empty final ∧
    CompletedItem flags hash signature.data key.data ptr address s final empty false false result

/-- After a matching commitment and an accepted encoding, the
unsupported key path reaches the public caller with error two. -/
theorem shapeReturn_of_weight (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (bad : ¬ Spend.HasKeyShape key.data) :
    Script.scriptCheck .none coins i tx = false ∧ Script.scriptCheck flags coins i tx = false ∧
    ∃ result, ReturnedShape flags tx i input coin hash signature key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 2 := by
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) empty⟩
  have no := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (.inl (Spend.keyParses_of_bad_shape bad))
  refine ⟨no, Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk size no, ?_⟩
  obtain ⟨loaded, ptr, address, array, fresh, s, t, h, path⟩ :=
    encoding_of_weight flags weight member selected seq pk size same
  obtain ⟨pos, sa⟩ := seq.bounds signature (by simp)
  have kb := (seq.bounds key (by simp)).2
  have allowed : KeyHash.Bip66.allowed flags signature.data = true := by
    cases code : KeyHash.Bip66.allowed flags signature.data
    case true => rfl
    obtain ⟨onFlag, denied⟩ :=
      (encodingFails flags (List.ne_nil_of_length_pos pos)).mp code
    rw [strict onFlag] at denied
    contradiction
  have check : EncodingThrough flags input.scriptSig.code.val hash signature key
      ptr address array fresh s t (fun _ _ _ first site v =>
        ∃ final, ShapeResult flags hash signature.data key.data ptr address array
          s first site v empty final) := by
    apply path.extend
    rintro out w z first site v _ pub _ enc decision ⟨_, _, _, _, _, view, _⟩
    rw [EncodingResult, allowed, ite_eq_left rfl] at decision
    have cursor : s.regs 18 = 0x4900 := h.lock.witness
    rw [cursor] at view
    exact h.shapeResult seq pub enc decision size bad view
  obtain ⟨value, w, z, first, site, v, seen, final, rejected⟩ := check.witness
  obtain ⟨_, _, depth⟩ := resultDepth rejected.state rejected.caller rejected.view
    (seen.origin h size) sa kb size
  obtain ⟨out, exit⟩ := depth.exit sa kb size
  obtain ⟨result, back⟩ := exit.finishFalse size sa kb
  have done : CompletedItem flags hash signature.data key.data ptr address
      s final empty false false result := ⟨out, exit, back⟩
  exact ⟨result, ⟨loaded, ptr, address, array, fresh, s, t, value, w, z, first, site, v,
    final, h, seen, rejected, done⟩, done.observe⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
