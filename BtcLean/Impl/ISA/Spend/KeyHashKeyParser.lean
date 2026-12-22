import BtcLean.Impl.ISA.Spend.KeyHashEncodingRequest
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagKey
import BtcLean.Impl.ISA.X86.EngineWitnessFlagKey

/-!
  # Both btcd key-parser entries with DERSIG disabled

  The signature and key encoding checks each return a nil error.
  Those linked returns select the call to parse the complete public
  key. Its outcome is a separate obligation.

  Checked claims:
  * Both actual key arguments agree with the selected unlocking payload.
  * All service permissions, method words and transaction records survive.
  * Script's encoding rule succeeds for these same signatures and flags.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Script.Interpreter
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rf r p u : Btcd.RiscV.State} {x xf g q v : X86.State}

/-- Both machines reach the key parser with their actual return
links and the exact same signature, method and key from this input. -/
structure KeyParserReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (u : Btcd.RiscV.State) (v : X86.State) (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The original consensus flags do not require DER encoding. -/
  disabled : flags.derSig = false
  /-- The RV64 parser received two nil errors and called the key primitive. -/
  rvCall : RV64.EngineWitness.WithWitness.KeyParserCall mr flags i signature key method p u a
  /-- The x86-64 parser received two nil errors and called the key primitive. -/
  xCall : X86.EngineWitness.WithWitness.KeyParserCall mx flags i signature key method q v b
  /-- Both program counters name the linked key primitive. -/
  entered : a.pc = btcdRV64ECDSAPubKeyParsesBase ∧ b.pc = btcdAMD64ECDSAPubKeyParsesBase
  /-- The key arguments have identical lengths and bytes. -/
  sameKey : a.regs 11 = b.regs 3 ∧ ∀ j, j < key.data.length →
    a.mem (a.regs 10 + word j) = b.mem (b.regs 0 + word j)
  /-- All bytes of the complete signature stay available for the next call. -/
  sameSignature : ∀ j, j < signature.data.length →
    a.mem (p.regs 13 + word j) = b.mem (q.regs 7 + word j)
  /-- Both saved method words remain identical. -/
  saved : (readLE a.mem (RV64.EngineWitness.KeyHash.encodingSP + 44) 4).truncate 32 =
    (readLE b.mem (X86.EngineWitness.KeyHash.valueFrame + 92) 4).truncate 32
  /-- The original receivers still embed the complete selected transaction. -/
  transaction : TxFixture.BodyAt a.mem (p.regs 16 + 8) i body ∧
    TxFixture.BodyAt b.mem (q.regs 9 + 8) i body
  /-- The independent Script encoding rule also returned successfully. -/
  rule : checkSignatureEncoding flags signature.data = .ok ()

/-- Both encoding checks return nil with DERSIG disabled and the
reloaded actual key reaches the two mapped parser primitives. -/
theorem EncodingReached.parseKey
    (checked : EncodingReached mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (off : flags.derSig = false) :
    ∃ a b, KeyParserReached mr mx flags body i signature key method p q u v a b := by
  obtain ⟨a, ra⟩ := checked.rvCall.parseKey parser.rvCall off
  obtain ⟨b, xb⟩ := checked.xCall.parseKey parser.xCall verifier.xCall seq off
  obtain ⟨pc, _, _, _, _, _, _, count, _, bytes⟩ := xb.request
  obtain ⟨_, _, _, _, _, _, _, _, _, saved⟩ := ra.path.held.saved
  refine ⟨a, b, off, ra, xb, ⟨ra.request.pc, pc⟩, ⟨ra.request.length.trans count.symm, ?_⟩,
    ?_, saved.trans xb.path.held.saved.1.symm, ?_, ?_⟩
  · exact fun j hj => (ra.request.input j hj).trans (bytes j hj).symm
  · exact fun j hj => (ra.sigBytes.2.2.1 j hj).trans (xb.sigBytes.2.2.1 j hj).symm
  · rw [parser.rvCall.engine, parser.xCall.engine]
    exact ⟨run.rvCaller.embedded ra.fields (RV64.EngineWitness.KeyHash.transactionKept ra.kept),
      run.xCaller.embedded xb.fields (X86.EngineWitness.KeyHash.transactionKept xb.kept)⟩
  rw [checked.rule, off]
  rfl

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
