import BtcLean.Impl.ISA.RV64.VerifyBackupMethodVerdict
import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingWitness

/-!
  # The selected RV64 signature hash invocation under consensus flags

  Nonempty keys of a supported shape and admitted signature encodings
  lead to the same linked method. The result retains both copies, the
  argument reads and the local expectation on the same checked path.

  Checked claims:
  * Every admitted reply at the earlier hash call leads to the selected method.
  * The interpreter's witness condition is part of the expected result.
  * The original caller supplies a concrete execution with the same operands.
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

/-- The encoding checks, key and signature copies, selected hash operands
and predicted verdict all refer to the same virtual method application. -/
structure MethodHash [supplied : Core.CallerMemory (BitVec 64)]
    (flags : Flags) (tx : Tx) (i : Nat) (coin : Coin) (hash left right : List UInt8)
    (ptr address array : Word) (first site v : State) (method : UInt8) (q : State) : Prop where
  /-- The mode is the last byte of the submitted signature. -/
  last : left.getLast? = some method
  /-- The two encoder checks precede the checker in this execution. -/
  entered : KeyHash.Bip66.EnteredChecker flags hash left right ptr address array first.regs site v
  /-- The virtual method takes a local copy of each input before calling SignatureHash. -/
  path : ∃ a b,
    KeyHash.CheckerAllocated hash left right ptr address array first.regs v a ∧
    KeyHash.CheckerTransferred hash left right ptr address array first.regs v.regs a b ∧
    KeyHash.AtSignatureHash hash left right ptr address array first.regs v.regs method b q
  /-- The actual operands identify this transaction, input, amount, script and method. -/
  operands : KeyHash.SelectedHash tx i coin hash left method q
  /-- The method stack contains the original consensus word. -/
  bits : readLE q.mem (deleteFrame + 200) 8 = KeyHash.Bip66.argument flags
  /-- The installed witness cursors still test emptiness on the selected input. -/
  view : WitnessView permissions q.mem 0x4900 (tx.inputWitness i).isEmpty

/-- Each checked path which passes both encoding checks reaches SignatureHash
with a local test and witness condition equal to the selected Script verdict. -/
theorem reachMethodHash_of_weight (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (good : Spend.HasKeyShape key.data) :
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
          ∃ method q, MethodHash flags tx i coin hash signature.data key.data ptr address array
              first site v method q ∧
            expectedMethodVerdict q = Script.scriptCheck flags coins i tx) := by
  intro raw empty sig lock r caller
  obtain ⟨loaded, ptr, address, array, fresh, s, t, entry, path⟩ :=
    encoding_of_weight flags weight member selected seq pk size same
  obtain ⟨method, last, _⟩ := Spend.scriptCheck_keyHashCode ordered selected spent seq pk size
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  have allowed : KeyHash.Bip66.allowed flags signature.data = true := by
    cases no : KeyHash.Bip66.allowed flags signature.data
    case true => rfl
    obtain ⟨onFlag, denied⟩ :=
      (encodingFails flags (List.ne_nil_of_length_pos pos)).mp no
    rw [strict onFlag] at denied
    contradiction
  refine ⟨loaded, ptr, address, array, fresh, s, t, entry, ?_⟩
  apply path.extend
  rintro out w z first site v done _ _ enc decision ⟨_, _, _, _, _, view, _⟩
  rw [EncodingResult, allowed, ite_eq_left rfl] at decision
  obtain ⟨a, b, q, grant, copy, call⟩ :=
    entry.signatureHash seq size done good last decision
  have cursor : s.regs 18 = 0x4900 := entry.lock.witness
  rw [cursor] at view
  obtain ⟨bits, held⟩ := methodWitness enc decision grant copy call bound view
  have keep := keepsInstalled (m := raw) (empty := empty) call.memory.inputs.image size
  have operands := call.selectedWith keep (Spend.TxLimits.of_weight weight member) selected size
  exact ⟨method, q, ⟨last, decision, ⟨a, b, grant, copy, call⟩, operands, bits, held⟩,
    methodVerdict call keep bits held weight member ordered selected spent seq pk size same
      strict good last⟩

/-- A concrete execution from the selected caller reaches the original hash
invocation with the signature's trailing byte and the expected Script verdict. -/
theorem existsMethodHash_of_weight (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (good : Spend.HasKeyShape key.data) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ ptr address array fresh s t out w z first site v method q,
      HashEntry (supplied := caller) flags sig hash signature key ptr address array fresh s t ∧
      ReachedEncoding flags sig hash signature key ptr address array
        fresh s t out w z first site v ∧
      MethodHash (supplied := caller) flags tx i coin hash signature.data key.data ptr address
        array first site v method q ∧
      q.pc = EvalImages.coreRV64SignatureHashBase ∧ signature.data.getLast? = some method ∧
      expectedMethodVerdict q = Script.scriptCheck flags coins i tx := by
  intro raw empty sig lock r caller
  obtain ⟨loaded, ptr, address, array, fresh, s, t, h, path⟩ :=
    reachMethodHash_of_weight flags weight member ordered selected spent seq pk size same
      strict good
  obtain ⟨out, w, z, first, site, v, reached, method, q, request, agrees⟩ := path.witness
  obtain ⟨_, _, _, _, call⟩ := request.path
  exact ⟨loaded, ptr, address, array, fresh, s, t, out, w, z, first, site, v, method, q, h,
    reached, request, call.pc, request.last, agrees⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
