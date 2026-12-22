import BtcLean.Impl.ISA.X86.EngineWitnessDerPropagation

/-!
  # Executing the x86-64 rejection selected by the DER classifier

  The checked call uses the original signature register, transaction
  context and actual DERSIG bit. It takes the branch of the independent
  classifier and propagates that exact error to the public caller.

  Checked claims:
  * Every conversion, allocation and assignment scratch choice leads to
    a checked rejection with the original typed error.
  * The path identifies the failed field on the original signature.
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

open TokenizerImages

variable {fault : DerFailure} {d q r c p e y result : State} {scratch temp : Memory}
  {sig h : List UInt8}

open RV64.EngineWitness (Segment)

variable {count : Nat} {pk : List UInt8} {start done back final : State}
  {left right box allocation assignment : Memory}

/-- The selected checker, conversion, parser and public return form a
single path for the field identified by the independent classifier. -/
def DerExecution (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (method : UInt8) (a t u v : State) (fault : DerFailure)
    (box allocation assignment : Memory) (final : State) : Prop :=
  DerFailure.classify signature.data = some fault ∧
    ∃ z c back y, DerBranch m flags i signature method t u v z ∧
      DerReturned fault box u z c back y ∧
      DerPropagation m fault signature a t y allocation assignment final

/-- The original DERSIG-enabled CHECKSIG activation rejects the classified
signature error at Execute's public caller for all three scratch choices. -/
theorem ReachedCheckSig.der_execute
    (check : ReachedCheckSig m sig h signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : ParserCall m flags i signature key s t)
    (entry : EncodingRequest m flags i signature key t u method)
    (length : SignatureLength m flags i signature method t u v)
    (on : flags.derSig = true)
    (bad : DerFailure.classify signature.data = some fault)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk))
    (box allocation assignment : Memory) :
    ∃ final, DerExecution m flags i signature method a t u v fault box allocation assignment final ∧
      DerObserved m fault final false := by
  have code := routeCode digest (parserData images) (routeExtras images)
  obtain ⟨z, branch⟩ := length.branch on
  have run := branch.errorEntry entry bad
  obtain ⟨c, call⟩ := run.request entry
  obtain ⟨back, reply⟩ := call.reply run entry (DigestLayout.dropCodeIn digest) code box
  obtain ⟨y, returned⟩ := reply.reject run entry
  obtain ⟨final, done⟩ :=
    returned.execute check verifier parser entry images digest allocation assignment
  exact ⟨final, ⟨bad, z, c, back, y, branch, returned, done⟩, done.observed⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
