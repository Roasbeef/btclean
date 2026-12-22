import BtcLean.Impl.ISA.Spend.KeyHashParseAnswers
import BtcLean.Impl.ISA.RV64.EngineWitnessDerKey
import BtcLean.Impl.ISA.X86.EngineWitnessDerKey

/-!
  # Both btcd parser entries after the signature encoding rule

  The two callers can require a strict prefix or skip the signature test.
  Retain the actual branch on both machines. Both cases use the original
  flag words and the same selected transaction at the key requests.

  Checked claims:
  * Strict acceptance follows the measured DER comparisons and nil returns.
  * Both requests expose identical key, signature and method bytes.
  * Every parse reply preserves the supplied engine and transaction.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody}
  {i : Nat} {input : TxIn} {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rf r p u a : Btcd.RiscV.State} {x xf g q v b : X86.State}

/-- Both linked callers reached key parsing through the branch selected
by the original flag word, including the strict path's actual length states. -/
def AdmittedKey (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (u : Btcd.RiscV.State) (v : X86.State) (a : Btcd.RiscV.State) (b : X86.State) : Prop :=
  if flags.derSig then
    ∃ ra xb rz xz, LengthReached mr mx flags body i signature method p q u v ra xb ∧
      RV64.EngineWitness.WithWitness.DerKey mr flags i signature key method p u ra rz a ∧
      X86.EngineWitness.WithWitness.DerKey mx flags i signature key method q v xb xz b
  else KeyParserReached mr mx flags body i signature key method p q u v a b

/-- Each admitted body reaches the linked key requests from the original
encoding calls without any additional key or method restriction. -/
theorem EncodingReached.admitted
    (checked : EncodingReached mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (seq : PushSequence sig [signature, key])
    (valid : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (branch : if flags.derSig then
        ∃ c d, LengthReached mr mx flags body i signature method p q u v c d
      else ∃ c d, KeyParserReached mr mx flags body i signature key method p q u v c d) :
    ∃ a b, AdmittedKey mr mx flags body i signature key method p q u v a b := by
  unfold AdmittedKey
  by_cases on : flags.derSig = true
  · rw [ite_eq_left on] at branch
    obtain ⟨ra, xb, length⟩ := branch
    have ne := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
    have ok := (DerFailure.classify_none_iff_strict ne).mpr (valid on)
    obtain ⟨rz, rv⟩ := length.rvPath.branch on
    obtain ⟨xz, x⟩ := length.xPath.branch on
    obtain ⟨a, rvKey⟩ := rv.parseKey checked.rvCall parser.rvCall ok
    obtain ⟨b, xKey⟩ := x.parseKey checked.xCall parser.xCall verifier.xCall seq ok
    refine ⟨a, b, ?_⟩
    rw [ite_eq_left on]
    exact ⟨ra, xb, rz, xz, length, rvKey, xKey⟩
  simpa only [ite_eq_right on] using branch

/-- The same two key requests feed the parser after either admitted branch. -/
theorem AdmittedKey.calls
    (path : AdmittedKey mr mx flags body i signature key method p q u v a b) :
    RV64.EngineWitness.WithWitness.KeyParserCall mr flags i signature key method p u a ∧
    X86.EngineWitness.WithWitness.KeyParserCall mx flags i signature key method q v b := by
  unfold AdmittedKey at path
  split at path
  · obtain ⟨_, _, _, _, _, rvKey, xKey⟩ := path
    exact ⟨rvKey.call, xKey.call⟩
  exact ⟨path.rvCall, path.xCall⟩

/-- Both key requests carry the same two input vectors, method and
selected transaction. Their flags are the original complete client words. -/
theorem AdmittedKey.agreement
    (path : AdmittedKey mr mx flags body i signature key method p q u v a b)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x) :
    a.pc = btcdRV64ECDSAPubKeyParsesBase ∧ b.pc = btcdAMD64ECDSAPubKeyParsesBase ∧
    a.regs 11 = b.regs 3 ∧
    (∀ j, j < key.data.length → a.mem (a.regs 10 + word j) = b.mem (b.regs 0 + word j)) ∧
    (∀ j, j < signature.data.length → a.mem (p.regs 13 + word j) = b.mem (q.regs 7 + word j)) ∧
    (readLE a.mem (RV64.EngineWitness.KeyHash.encodingSP + 44) 4).truncate 32 =
      (readLE b.mem (X86.EngineWitness.KeyHash.valueFrame + 92) 4).truncate 32 ∧
    readLE a.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
    readLE b.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
    TxFixture.BodyAt a.mem (p.regs 16 + 8) i body ∧
    TxFixture.BodyAt b.mem (q.regs 9 + 8) i body := by
  obtain ⟨ra, xb⟩ := path.calls
  obtain ⟨pc, _, _, _, _, _, _, count, _, bytes⟩ := xb.request
  obtain ⟨_, _, _, _, _, _, _, _, _, saved⟩ := ra.path.held.saved
  refine ⟨ra.request.pc, pc, ra.request.length.trans count.symm, ?_, ?_,
    saved.trans xb.path.held.saved.1.symm, ?_⟩
  · exact fun j hj => (ra.request.input j hj).trans (bytes j hj).symm
  · exact fun j hj => (ra.sigBytes.2.2.1 j hj).trans (xb.sigBytes.2.2.1 j hj).symm
  rw [parser.rvCall.engine, parser.xCall.engine]
  exact ⟨ra.fields.argument, xb.fields.argument,
    run.rvCaller.embedded ra.fields (RV64.EngineWitness.KeyHash.transactionKept ra.kept),
    run.xCaller.embedded xb.fields (X86.EngineWitness.KeyHash.transactionKept xb.kept)⟩

/-- Each admitted key and optional signature parse preserves the actual
engine flags and the complete represented transaction on both machines. -/
theorem AdmittedKey.answers
    (path : AdmittedKey mr mx flags body i signature key method p q u v a b)
    (checked : EncodingReached mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) :
    AnswersReached mr mx flags body i signature key method p q a b := by
  obtain ⟨rc, xc⟩ := path.calls
  constructor
  · apply (rc.answers checked.rvCall parser.rvCall seq).continueWith
    intro w exit
    rw [parser.rvCall.engine]
    exact ⟨exit, exit.fields.argument,
      run.rvCaller.embedded exit.fields (RV64.EngineWitness.KeyHash.transactionKept exit.kept)⟩
  apply (xc.answers parser.xCall verifier.xCall seq).continueWith
  intro w exit
  rw [parser.xCall.engine]
  exact ⟨exit, exit.fields.argument,
    run.xCaller.embedded exit.fields (X86.EngineWitness.KeyHash.transactionKept exit.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
