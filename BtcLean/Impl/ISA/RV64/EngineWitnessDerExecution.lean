import BtcLean.Impl.ISA.RV64.EngineWitnessDerPropagation

/-!
  # The failed RV64 signature encoding at the public return

  The input classifier chooses a single typed error, and every permitted
  private stack response must return that same error to Execute's caller.

  Checked claims:
  * The selected DER failure returns through its typed CHECKSIG path.
  * The classifier, interface and public nil test agree on this execution.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open TokenizerImages

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}
  {fault : DerFailure} {d q r c p e y result final : State} {scratch temp : Memory}
  {sig h : List UInt8}

variable {pk : List UInt8} {start done back : State}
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
    (check : ReachedCheckSig m flags i sig h signature key start done left right a)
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
  have code := routeCode digest (verifierText images) (parserData images) (routeExtras images)
  have drop : DropImages permissions live old m :=
    ⟨DigestLayout.reloadIn digest 42 rfl (text 35 rfl (by decide +kernel)),
      DigestLayout.reloadIn digest 18 rfl (text 22 rfl (by decide +kernel)),
      DigestLayout.reloadIn digest 11 rfl (text 18 rfl (by decide +kernel)),
      DigestLayout.reloadIn digest 55 rfl (descriptor 43 rfl (by decide +kernel))⟩
  obtain ⟨z, branch⟩ := length.branch on
  have run := branch.errorEntry bad
  obtain ⟨c, call⟩ := run.request entry drop
  obtain ⟨back, reply⟩ := call.reply run entry drop code box
  obtain ⟨y, returned⟩ := reply.reject run entry
  obtain ⟨final, done⟩ :=
    returned.execute check verifier parser entry images digest allocation assignment
  exact ⟨final, ⟨bad, z, c, back, y, branch, returned, done⟩, done.observed⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
