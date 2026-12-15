import BtcLean.Impl.ISA.X86.EngineWitnessPatternCode
import BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovalX86

/-!
  # The x86-64 removal pattern's allocation request

  Checked claims:
  * The same legacy signing path measures the program
    and reaches the allocator through the linked push encoder.
  * The encoder passes the exact capacity of the complete Script
    signature push, retaining the selected signature and method.
  * Later proofs can continue from this call without choosing new
    parser or hash responses.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Continue the checked path from the same removeSignature entry.
The signer view and the independent Script calculation stay linked
to that state through all earlier service choices. -/
def XLegacyThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) (next : X86.State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := payToPubKeyHashScript hash
  let m := verifierMemory tx.body i input sig hash
  let r := Split.regs i pk
  (∃ entry : Entry (X86.UserSpan permissions.readable) m old (r 7) (r 6) i
      tx.body.inputs.val.length sig.length, entry.script = 0xc000 ∧
    entry.cap = word sig.length ∧
    ∀ j (hj : j < sig.length), m (entry.script + word j) = sig[j].toBitVec) ∧
  r 8 = 0 ∧ r 0 = 0x9000 ∧ r 3 = word pk.length ∧ r 1 = word pk.length ∧
  (∀ j (hj : j < pk.length), m (r 0 + word j) = pk[j].toBitVec) ∧
  CheckSigThroughIn m i sig hash signature key fun a =>
    ∃ s t u out method, KeyParserEntry m tx.body i sig hash signature key a s t u out method ∧
      Parsed t out method signature key fun v => ∃ w y b d z r x j,
        ParseReturned t v w method signature key ∧ VerifierSelected t w y ∧
        VerifierRecord t y b ∧ Constructed b d ∧ Copied signature d z ∧
        Routed z r ∧ z.regs 7 = 0 ∧ SigVerifierCall z r ∧
        LegacyVerifier.At r.mem (r.regs 0) tx.body i hash signature.data key.data method ∧
        LegacyMethod r x ∧
        LegacyVerifier.At x.mem (x.regs 0 - 8) tx.body i hash signature.data key.data method ∧
        RemovalEntry r x j ∧ RemovalInputs t j hash signature ∧
        Script.findAndDelete (ShaReply.argument j.mem (j.regs 0) (j.regs 3))
          (Script.pushEncoding (ShaReply.argument j.mem (j.regs 7) (j.regs 6))) =
          keyHashCode hash signature.data ∧
        LegacyVerifier.At j.mem (r.regs 0) tx.body i hash signature.data key.data method ∧
        LegacyVerifier.scriptCode j.mem (r.regs 0) = keyHashCode hash signature.data ∧
        LegacyVerifier.digest j.mem (r.regs 0) =
          Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32 ∧
        verdict = Ecdsa.verifyEncoded false (TxRead.slice j.mem (r.regs 0 + 64))
          (TxRead.slice j.mem (r.regs 0 + 40)) (LegacyVerifier.digest j.mem (r.regs 0)).bytes ∧
        next j

/-- The same checked prefix reaches any further conclusion following
from the removal call, its measured operands and the current result. -/
theorem XLegacyThrough.advance {verdict : Bool} {P Q : X86.State → Prop}
    (path : XLegacyThrough tx i input hash signature key verdict P)
    (more : ∀ {r x j t}, RemovalEntry r x j → RemovalInputs t j hash signature → P j → Q j) :
    XLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result, rest⟩
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, invoke, reads, deletion, view, code, digest, result, more invoke reads rest⟩

/-- removeSignature calls the encoder, which requests a new byte
slice for the selected signature and its complete push header. -/
def XLegacyPattern (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  XLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
      PatternSaved signature j k ∧ PatternCode k.mem

/-- The actual signature and locking program reach the guarded
allocation through the measured removal and encoding calls. -/
theorem xLegacyPattern (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyPattern tx i input hash signature key (scriptCheck .none coins i tx) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ :=
    xLegacyRemoval bounds ordered selected spent unlock locking size same passed
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, verdict⟩
  have parser := entry.encoding.parser
  have installed := verifierInstalled (body := tx.body)
    (List.getElem?_eq_some_iff.mp selected).choose (bounds.inputs.trans (by decide))
    unlock size input
  have kept := parser.kept.trans ((((built.kept back choice done).trans copy.kept).trans
    route.kept).trans (invoke.kept step))
  obtain ⟨l, start⟩ := invoke.pattern
  obtain ⟨k, request⟩ := start.allocate invoke reads
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, invoke, reads, deletion, view, code, digest, verdict, l, k, start, request,
    request.saved start invoke reads parser unlock, request.code start invoke installed.1 kept⟩

/-- The same script and complete original signature reach the
allocation in any represented transaction within the weight limit. -/
theorem xLegacyPattern_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyPattern tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyPattern (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
