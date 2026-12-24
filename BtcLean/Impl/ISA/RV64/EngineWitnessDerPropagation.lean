import BtcLean.Impl.ISA.RV64.EngineWitnessDerRejected
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRoute

/-!
  # From the RV64 encoding rejection to Execute

  Carry the same error interface through both parser returns, the two
  verifier copies, the positive classification and all outer returns.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * Each allocator and assignment response leads back to the original caller.
  * The public caller observes the error from that very execution.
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

/-- The checked returns and both runtime responses propagate one typed
error from the parser's resume state all the way to Execute's caller. -/
def DerPropagation (m : Memory) (fault : DerFailure) (signature : Script.Token)
    (a t y : State) (allocation assignment : Memory) (final : State) : Prop :=
  ∃ w b d q r v c p out result, DerParsed t y w ∧ DerRecord w b ∧
    DerConstructed m fault t b d ∧ DerCopied m fault signature a d q ∧
    DerIssue fault q r ∧ FreshIssue allocation r v ∧ DerClassify fault v c ∧
    DerAnswer assignment c p ∧ DerHandler m fault a p out ∧ EqualReturns out result ∧
    DerRejected m fault result final

/-- The parser, constructor and handler propagate the checked DER
error through every permitted service reply to Execute. -/
theorem DerReturned.executeWithFrame (returned : DerReturned fault box u z c back y)
    (check : ReachedCheckSig m flags i sig h signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : SignatureParserFrame m flags i signature s t)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk))
    (allocation assignment : Memory) :
    ∃ final, DerPropagation m fault signature a t y allocation assignment final := by
  have code := routeCode digest (verifierText images) (parserData images) (routeExtras images)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨w, parsed⟩ := returned.parseWithFrame entry parser
  obtain ⟨b, record⟩ := parsed.recordWithFrame returned entry parser
  obtain ⟨d, built⟩ := record.constructWithFrame parsed returned entry parser
  obtain ⟨q, copies⟩ := built.copiesWithFrame parser verifier code
  obtain ⟨r, issue⟩ := copies.request code
  obtain ⟨v, fresh⟩ := issue.allocate allocation
  obtain ⟨site, classify⟩ := issue.classify fresh
  obtain ⟨p, answer⟩ := classify.serve assignment
  obtain ⟨out, handler⟩ := answer.leave classify fresh issue copies
  obtain ⟨result, step⟩ := handler.step call
    (DigestLayout.reloadIn digest 37 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reloadIn digest 26 rfl (text 24 rfl (by decide +kernel)))
  obtain ⟨final, rejected⟩ := handler.reject step (execution digest)
    (Segment.Installed.mapped (i := 55) digest rfl)
  exact ⟨final, w, b, d, q, r, v, site, p, out, result, parsed, record, built, copies, issue,
    fresh, classify, answer, handler, step, rejected⟩

/-- The original parser, verifier and handler receive the signature
error and retain its concrete object through every admitted service reply. -/
theorem DerReturned.execute (returned : DerReturned fault box u z c back y)
    (check : ReachedCheckSig m flags i sig h signature key start done left right a)
    (verifier : VerifierCall m flags i sig signature key a s)
    (parser : ParserCall m flags i signature key s t)
    (entry : EncodingRequest m flags i signature key t u method)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk))
    (allocation assignment : Memory) :
    ∃ final, DerPropagation m fault signature a t y allocation assignment final :=
  returned.executeWithFrame check verifier parser.signatureFrame entry.signatureFrame
    images digest allocation assignment

/-- The nil test rejects the typed error at the original public caller. -/
theorem DerPropagation.observed
    (run : DerPropagation m fault signature a t y allocation assignment final) :
    DerObserved m fault final false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rejected⟩ := run
  exact rejected.observed

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
