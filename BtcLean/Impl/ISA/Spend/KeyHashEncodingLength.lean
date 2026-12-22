import BtcLean.Impl.ISA.Spend.KeyHashEncodingRequest
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagLength
import BtcLean.Impl.ISA.X86.EngineWitnessFlagLength

/-!
  # The first two btcd DERSIG comparisons on a selected signature

  Each machine branches on the actual body length. Script's strict
  predicate excludes both size errors. A signature of one byte takes
  the short-body branch even though an empty full signature is exempt.

  Checked claims:
  * Both machines evaluate the same length and keep the same transaction.
  * Out-of-range bodies give Script's DER error.
  * A lone hash-type byte reaches the short-body instruction on both.

  The length branches stop before the linked error construction or
  any checks on the contents of an in-range body.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rf r p u a : Btcd.RiscV.State} {x xf g q v b : X86.State}

/-- The two checked comparisons use the same prefix and original
receiver. Both out-of-range branches correspond to Script's DER error. -/
structure LengthReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (u : Btcd.RiscV.State) (v : X86.State) (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The original flags require strict DER encoding. -/
  enabled : flags.derSig = true
  /-- The checked RV64 path follows the represented length. -/
  rvPath : RV64.EngineWitness.WithWitness.SignatureLength mr flags i signature method p u a
  /-- The checked x86-64 path follows that same length. -/
  xPath : X86.EngineWitness.WithWitness.SignatureLength mx flags i signature method q v b
  /-- Both registers contain the exact original consensus word. -/
  loaded : a.regs 5 = b.regs 2 ∧ b.regs 2 = btcdFlagArgument flags
  /-- All payload bytes, including the method, still agree at the two pointers. -/
  sameBytes : a.regs 12 = b.regs 1 ∧ ∀ j, j < signature.data.length →
    a.mem (a.regs 11 + word j) = b.mem (b.regs 3 + word j)
  /-- The embedded transactions remain available to each checker. -/
  transaction : TxFixture.BodyAt a.mem (a.regs 10 + 8) i body ∧
    TxFixture.BodyAt b.mem (b.regs 0 + 8) i body
  /-- The same out-of-range lengths force the independent DER error. -/
  invalid : (signature.data.dropLast.length < 8 ∨ 72 < signature.data.dropLast.length) →
    checkSignatureEncoding flags signature.data = .error .sigDer

/-- The checked length branches and the independent DER test inspect
the same signature body excluding the final method byte. -/
theorem EncodingReached.length
    (checked : EncodingReached mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (on : flags.derSig = true) :
    ∃ a b, LengthReached mr mx flags body i signature method p q u v a b := by
  obtain ⟨a, ra⟩ := checked.rvCall.length parser.rvCall on
  obtain ⟨b, xb⟩ := checked.xCall.length parser.xCall verifier.xCall seq on
  refine ⟨a, b, on, ra, xb, ⟨ra.flagsWord.trans xb.flagsWord.symm, xb.flagsWord⟩,
    ⟨ra.args.2.1.trans xb.args.2.1.symm, ?_⟩, ?_, ?_⟩
  · exact fun j hj => (ra.bytes.2.2.1 j hj).trans (xb.bytes.2.2.1 j hj).symm
  · rw [ra.engine, xb.engine]
    exact ⟨run.rvCaller.embedded ra.fields (RV64.EngineWitness.KeyHash.transactionKept ra.kept),
      run.xCaller.embedded xb.fields (X86.EngineWitness.KeyHash.transactionKept xb.kept)⟩
  intro bad
  have invalid : Der.isStrict signature.data.dropLast = false := by
    cases valid : Der.isStrict signature.data.dropLast
    · rfl
    have lo := Der.le_length_of_isStrict valid
    have hi := Der.length_le_of_isStrict valid
    omega
  rw [checked.rule, on, invalid]
  rfl

/-- A full signature containing only a hash type reaches both short
branches with length zero and fails the independent DERSIG rule. -/
theorem LengthReached.one_byte
    (path : LengthReached mr mx flags body i signature method p q u v a b)
    (single : signature.data = [method]) :
    a.regs 12 = 0 ∧ b.regs 1 = 0 ∧ a.pc = btcdRV64CheckSignatureEncodingBase + 1052 ∧
      b.pc = btcdAMD64CheckSignatureEncodingBase + 1249 ∧
      checkSignatureEncoding flags signature.data = .error .sigDer := by
  refine ⟨?_, ?_, ?_, ?_, path.invalid (by simp [single])⟩
  · rw [path.rvPath.args.2.1, single]
    rfl
  · rw [path.xPath.args.2.1, single]
    rfl
  · rw [path.rvPath.pc, single]
    rfl
  rw [path.xPath.pc, single]
  rfl

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
