import RattleEncodingContinuation
import BtcLean.Impl.ISA.Spend.KeyHashEncodingLength

/-!
  # The x86-64 processor checkpoint and the RV64 length witness

  The caller and the two checked architectures use the same measured
  transaction, method and signature. The x86-64 component is the
  endpoint of the processor segment from the parser's exact call.

  Checked claims:
  * The established LengthReached relation holds at the processor's
    eleven- or fourteen-cycle checkpoint.
  * The same initial x86-64 call supplies the full encoding decision.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean (TxBody TxIn Tx Coin)
open BtcLean.Script (Token scriptCheck payToPubKeyHashScript)
open BtcLean.Impl.ISA.Spend (PushSequence keyHashSignature)
open BtcLean.Impl.ISA.Spend.FlaggedConstructors
  (EncodingReached ParserReached VerifierReached Returned LengthReached)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {mr mx : Memory} {flags : BtcLean.Script.Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rf r p u a : BtcLean.Impl.Btcd.RiscV.State} {x xf g q v b : State}

/-- The x86-64 endpoint inside the paired length relation is the one
reached in eleven or fourteen processor cycles. -/
theorem btcd_encoding_pair
    (checked : EncodingReached mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (on : flags.derSig = true) :
    ∃ a, ConcreteSegment permissions v (fun k b =>
      k = (if signature.data.dropLast.length < 8 then 11 else 14) ∧
      LengthReached mr mx flags body i signature method p q u v a b) := by
  obtain ⟨a, _, prior⟩ := checked.length parser verifier run seq on
  have ra := prior.rvPath
  obtain ⟨k, b, trace, ⟨cycles, xb⟩, physical⟩ :=
    btcd_parser_length checked.xCall parser.xCall verifier.xCall seq on
  refine ⟨a, k, b, trace, ⟨cycles, on, ra, xb, ⟨ra.flagsWord.trans xb.flagsWord.symm, xb.flagsWord⟩,
    ⟨ra.args.2.1.trans xb.args.2.1.symm, ?_⟩, ?_, prior.invalid⟩, physical⟩
  · exact fun j hj => (ra.bytes.2.2.1 j hj).trans (xb.bytes.2.2.1 j hj).symm
  · rw [ra.engine, xb.engine]
    exact ⟨run.rvCaller.embedded ra.fields (RV64.EngineWitness.KeyHash.transactionKept ra.kept),
      run.xCaller.embedded xb.fields (EngineWitness.KeyHash.transactionKept xb.kept)⟩

/-- Both paired checker entries, the x86-64 processor's complete
encoding decision and its matching RV64 length checkpoint. -/
def PairedEncoding (mr mx : Memory) (flags : BtcLean.Script.Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (p : BtcLean.Impl.Btcd.RiscV.State) (q : State)
    (method : UInt8) (u : BtcLean.Impl.Btcd.RiscV.State) (v : State) : Prop :=
  EncodingReached mr mx flags body i signature key p q method u v ∧
  ConcreteSegment permissions v (EncodingContinuation mx flags i signature key method q v) ∧
  (flags.derSig = true → ∃ a, ConcreteSegment permissions v (fun k b =>
    k = (if signature.data.dropLast.length < 8 then 11 else 14) ∧
    LengthReached mr mx flags body i signature method p q u v a b))

/-- The original paired parser entries determine both linked signature
calls and the x86-64 processor outcomes without assuming any verdict. -/
theorem paired_encoding
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) :
    ∃ method u v, PairedEncoding mr mx flags body i signature key p q method u v := by
  obtain ⟨method, u, v, checked⟩ := parser.encoding verifier run seq
  exact ⟨method, u, v, checked,
    btcd_encoding_continuation checked.xCall parser.xCall verifier.xCall seq,
    btcd_encoding_pair checked parser verifier run seq⟩

#assert_axioms btcd_encoding_pair
#assert_axioms paired_encoding

end BtcLean.Impl.ISA.X86.Rattle
