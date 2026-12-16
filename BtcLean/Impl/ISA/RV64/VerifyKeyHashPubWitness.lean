import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubSingle

/-!
  # A concrete RV64 public return after parser rejection

  Keep each intermediate state in the execution from CHECKSIG to
  the verifier's return. The same verifier invocation both produces
  the zero and resumes the checker that allocated the signature.

  Checked claims:
  * The parser contracts are inhabited on the actual path from the two pushes.
  * The checked return reaches the original public link with error two and zero in a0.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

open BtcLean.Impl.ISA.SpendImages
open Core.Legacy (caller)
open BtcLean.Secp256k1
open VerifySequenceFixture (live regs)
open Tokenizer (Keeps)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sig pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {encode : Point → Vector UInt8 64} {verdict : Bool}

/-- A complete rejection follows the same checked invocation from
the hash caller through both parsers when needed, through the helper
and interpreter, and out of VerifyScript. -/
def SingleRejection (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (method : UInt8) (ptr address array : Word)
    (s final : State) : Prop :=
  let _ := caller tx i coin
  ∃ t w x v p y u z out start back,
    SingleAt tx i coin hash signature key method false ptr address array s t w x ∧
    ParseRejection encode signature key x v p y ∧
    CheckerRelease signature.length w.regs y u ∧ HelperReturned false t u z ∧
    FalseOutput hash signature key ptr address array z out ∧
    CheckedTrace permissions out start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
    Verify.StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4 [] start back ∧
    Returns permissions back (· = final) ∧ final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
    final.regs 10 = 0 ∧ (readLE final.mem 0x4000 4).truncate 32 = 2 ∧
    Keeps live (storeLE 4 out.mem 0x4000 2) final.mem

/-- Instantiating the comparison and crypto responses gives a real
execution with a decoded final return and the original register frame. -/
theorem RejectsSingle.witness
    (h : RejectsSingle encode tx i input coin hash sig pub method false)
    (shape : Spend.HasKeyShape pub.data) :
    ∃ ptr address array s final,
      SingleRejection encode tx i coin hash sig.data pub.data method ptr address array s final := by
  let _ := caller tx i coin
  obtain ⟨ptr, address, array, s, t, w, x, prefixRun, parsers, after⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) h
  have bound := keyCopyLength shape
  obtain ⟨v, p, y, parsed⟩ := parsers.witness (by omega)
  obtain ⟨u, z, out, release, helper, exit, start, back, path, entry, deleted, before, final,
    trace, dec, last, pc, restored, result, status, kept⟩ := after v p y parsed.1 parsed.2.2.1
  exact ⟨ptr, address, array, s, final, t, w, x, v, p, y, u, z, out, start, back,
    prefixRun, parsed, release, helper, exit, path, entry, deleted,
    ⟨before, final, trace, dec, last, rfl⟩, pc, restored, result, status, kept⟩

/-- Either parser failure on this family of matched P2PKH inputs
admits a complete execution to the public rejection. -/
theorem existsSingleRejection_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (bad : Spend.keyParses pub.data = false ∨ sig.data.dropLast = []) :
    ∃ ptr address array s final,
      SingleRejection encode tx i coin hash sig.data pub.data method ptr address array s final := by
  obtain ⟨verdict, rejected⟩ := rejectSingle_of_weight encode weight member ordered selected spent
    seq pk size same shape last single missing bad
  rw [verdict] at rejected
  exact rejected.witness shape

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
