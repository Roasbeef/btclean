import BtcLean.Impl.ISA.Spend.KeyHashMatch
import BtcLean.Impl.ISA.Spend.SignatureGate
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEncoding
import BtcLean.Impl.ISA.X86.EngineWitnessFlagEncoding

/-!
  # Both flagged btcd parsers call the signature encoding check

  The last byte of the represented signature is a separate method
  word on each machine. Each checker receives exactly the remaining
  bytes, including the empty prefix of a one-byte signature.

  Checked claims:
  * Both calls save the same method and supply the same DER body.
  * The same original engine flags and transaction reach both checks.
  * Script applies its nonempty signature rule to that body.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token}
  {rv rf r p : Btcd.RiscV.State} {x xf g q : X86.State}

/-- The actual encoding calls agree on the full flag field, selected
transaction and method byte, and pass only the signature prefix. -/
structure EncodingReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (p : Btcd.RiscV.State) (q : X86.State)
    (method : UInt8) (u : Btcd.RiscV.State) (v : X86.State) : Prop where
  /-- The RV64 parser reached its linked checker. -/
  rvCall : RV64.EngineWitness.WithWitness.EncodingRequest mr flags i signature key p u method
  /-- The x86-64 parser reached its linked checker. -/
  xCall : X86.EngineWitness.WithWitness.EncodingRequest mx flags i signature key q v method
  /-- The program counters are the two actual encoding entries. -/
  entered : u.pc = btcdRV64CheckSignatureEncodingBase ∧ v.pc = btcdAMD64CheckSignatureEncodingBase
  /-- The selected full signature consists of the DER body and the saved byte. -/
  payload : signature.data = signature.data.dropLast ++ [method]
  /-- Both saved method words are identical. -/
  saved : (readLE u.mem (RV64.EngineWitness.KeyHash.encodingSP + 44) 4).truncate 32 =
    (readLE v.mem (X86.EngineWitness.KeyHash.valueFrame + 92) 4).truncate 32
  /-- The supplied slices have the same length and every corresponding byte agrees. -/
  sameBody : u.regs 12 = v.regs 1 ∧ ∀ j, j < signature.data.dropLast.length →
    u.mem (u.regs 11 + word j) = v.mem (v.regs 3 + word j)
  /-- Both receivers expose the caller's original flags and selected input index. -/
  arguments : readLE u.mem (u.regs 10 + 0) 4 = btcdFlagArgument flags ∧
    readLE v.mem (v.regs 0 + 0) 4 = btcdFlagArgument flags ∧
    readLE u.mem (u.regs 10 + 72) 8 = word i ∧ readLE v.mem (v.regs 0 + 72) 8 = word i
  /-- The receivers still contain all original transaction records. -/
  transaction : TxFixture.BodyAt u.mem (u.regs 10 + 8) i body ∧
    TxFixture.BodyAt v.mem (v.regs 0 + 8) i body
  /-- Script checks this exact body when DERSIG is enabled. -/
  rule : checkSignatureEncoding flags signature.data =
    if flags.derSig && !Der.isStrict signature.data.dropLast then .error .sigDer else .ok ()

/-- Both linked calls separate the selected method byte from the
actual prefix whose encoding Script tests under DERSIG. -/
theorem ParserReached.encoding (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) :
    ∃ method u v, EncodingReached mr mx flags body i signature key p q method u v := by
  obtain ⟨method, u, rc⟩ := parser.rvCall.encoding
  obtain ⟨byte, v, xc⟩ := parser.xCall.encoding verifier.xCall seq
  have eq := Option.some.inj (xc.last.symm.trans rc.last)
  subst byte
  obtain ⟨ne, rule⟩ := keyHash_push_encoding flags seq
  refine ⟨method, u, v, rc, xc, ⟨rc.call.pc, xc.call.2.1⟩, ?_,
    rc.saved.trans xc.state.saved.1.symm, ⟨rc.prefixBytes.1.trans xc.prefixBytes.1.symm, ?_⟩,
    ?_, ?_, rule⟩
  · have last := rc.last
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last, List.dropLast_append_getLast]
  · exact fun j hj => (rc.prefixBytes.2 j hj).trans (xc.prefixBytes.2 j hj).symm
  · rw [rc.engine, xc.engine]
    exact ⟨rc.fields.argument, xc.fields.argument, rc.fields.index, xc.fields.index⟩
  rw [rc.engine, xc.engine]
  exact ⟨run.rvCaller.embedded rc.fields (RV64.EngineWitness.KeyHash.transactionKept rc.kept),
    run.xCaller.embedded xc.fields (X86.EngineWitness.KeyHash.transactionKept xc.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
