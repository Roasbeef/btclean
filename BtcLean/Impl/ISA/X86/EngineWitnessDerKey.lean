import BtcLean.Impl.ISA.X86.EngineWitnessDerPass
import BtcLean.Impl.ISA.X86.EngineWitnessFlagKey

/-!
  # The x86-64 key parser after successful DERSIG

  Checked claims:
  * The same checked return that passed DERSIG feeds the key check.
  * The checked continuation restores the original key, signature,
    method and caller state at the linked primitive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- The DERSIG return, key encoding check and key primitive call
share one checked trace and the original caller's registers. -/
structure DerKey (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (t u v z out : State) : Prop where
  /-- The checker read the selected signature from this invocation. -/
  branch : DerBranch m flags i signature method t u v z
  /-- The actual DER prefix passed each encoding test. -/
  passed : DerFailure.classify signature.data = none
  /-- The return through the parser's link resumes at the same state the caller uses. -/
  path : ∃ y, Returns permissions z (· = y) ∧
    EncodingReturned permissions valueFrame u y ∧ CheckedTrace permissions y out
  /-- The primitive receives the actual selected inputs. -/
  call : KeyParserCall m flags i signature key method t u out

/-- Every selected prefix that passes strict encoding reaches the key parser
through the measured nil return and the original key check. -/
theorem DerBranch.parseKey {sig : List UInt8}
    (run : DerBranch m flags i signature method t u v z)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key])
    (ok : DerFailure.classify signature.data = none) :
    ∃ out, DerKey m flags i signature key method t u v z out := by
  obtain ⟨y, tail, first⟩ := run.pass entry ok
  obtain ⟨out, call, trace⟩ := entry.parseKeyAfter parser verifier seq first
  exact ⟨out, run, ok, ⟨y, tail, first, trace⟩, call⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
