import BtcLean.Impl.ISA.X86.EngineWitnessDerRejected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagRoute

/-!
  # From a typed x86-64 checker return to the public caller

  The parser receives the exact error interface returned by the checked
  signature method. Both record copies and the positive type assignment
  precede the handler return. All checked continuations share their endpoints.

  Checked claims:
  * Every converted error and every allocation and assignment response
    reaches Execute's original caller with the same boxed error.
  * The final interface and its nil test are recoverable from that path.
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

/-- The checked returns and both runtime responses propagate one typed
error from the parser's resume state all the way to Execute's caller. -/
def DerPropagation (m : Memory) (fault : DerFailure) (signature : Script.Token)
    (a t y : State) (allocation assignment : Memory) (final : State) : Prop :=
  ∃ w b d q r v c p out result, DerParsed t y w ∧ DerRecord t w b ∧
    DerConstructed m fault t b d ∧ DerCopied m fault signature a d q ∧
    DerIssue fault q r ∧ FreshIssue allocation r v ∧ DerClassify fault v c ∧
    DerAnswer assignment c p ∧ DerHandler fault a p out ∧ EqualReturns out result ∧
    DerRejected m fault result final

/-- The returned DER error reaches the selected Execute caller through
the original verifier and the two live return frames. -/
theorem DerReturned.executeWithFrame (returned : DerReturned fault box u z c back y)
    (check : ReachedCheckSig m sig h signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : ParserReturnFrame m flags i signature s t)
    (entry : EncodingReturnFrame m t u method)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk))
    (allocation assignment : Memory) :
    ∃ final, DerPropagation m fault signature a t y allocation assignment final := by
  have code := routeCode digest (parserData images) (routeExtras images)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨w, parsed⟩ := returned.parseWithFrame entry parser verifier
  obtain ⟨b, record⟩ := parsed.recordWithFrame returned entry parser verifier
  obtain ⟨d, built⟩ := record.constructWithFrame parsed returned entry parser verifier
  obtain ⟨q, copies⟩ := built.copiesWithFrame parser verifier call code
  obtain ⟨r, issue⟩ := copies.request code
  obtain ⟨v, fresh⟩ := issue.allocate allocation
  obtain ⟨site, classify⟩ := issue.classify fresh
  obtain ⟨p, answer⟩ := classify.serve assignment
  obtain ⟨out, handler⟩ := answer.leave classify fresh issue copies
  obtain ⟨result, step⟩ := handler.step call (DigestLayout.dispatchCodeIn digest)
  obtain ⟨final, rejected⟩ := handler.reject step call (DigestLayout.executeCodeIn digest)
    (DigestLayout.dropCodeIn digest)
  exact ⟨final, w, b, d, q, r, v, site, p, out, result, parsed, record, built, copies, issue,
    fresh, classify, answer, handler, step, rejected⟩

/-- The original parser, verifier and handler receive the signature
error and retain its concrete object through every admitted service reply. -/
theorem DerReturned.execute (returned : DerReturned fault box u z c back y)
    (check : ReachedCheckSig m sig h signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : ParserCall m flags i signature key s t)
    (entry : EncodingRequest m flags i signature key t u method)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk))
    (allocation assignment : Memory) :
    ∃ final, DerPropagation m fault signature a t y allocation assignment final := by
  exact returned.executeWithFrame check verifier parser.returnFrame entry.returnFrame
    images digest allocation assignment

/-- The nil test rejects the typed error at the original public caller. -/
theorem DerPropagation.observed
    (run : DerPropagation m fault signature a t y allocation assignment final) :
    DerObserved m fault final false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rejected⟩ := run
  exact rejected.observed

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
