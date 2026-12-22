import RattleEncodingService
import RattleEncodingSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagRoute

/-!
  # Both encoding callers supply the service and its descriptor

  The same installed transaction and verifier segments used by the
  original path also supply the conversion code, table and type size.

  Checked claims:
  * The existing paired statement implies the processor's service
    result without any new image or parameter hypothesis.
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

open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash (routeCode)

/-- The digest and verifier bytes installed by the actual transaction
are sufficient for both processor segments and the external service. -/
theorem PairedEncoding.service
    (checked : PairedEncoding mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) :
    ServedEncoding mx flags i signature key method q v := by
  have caller := run.xCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have images := (installed caller.valid fit caller.sigSmall caller.pkSmall run.xCaller.installed).1
  have digest := run.digestImages.2
  exact btcd_encoding_service checked.1.xCall parser.xCall verifier.xCall seq
    (EngineWitness.DigestLayout.dropCodeIn digest)
    (routeCode digest (parserData images) (routeExtras images))

#assert_axioms PairedEncoding.service

end BtcLean.Impl.ISA.X86.Rattle
