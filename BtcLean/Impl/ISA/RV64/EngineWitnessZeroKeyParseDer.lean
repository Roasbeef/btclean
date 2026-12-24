import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParseCall
import BtcLean.Impl.ISA.RV64.EngineWitnessDerExecution
import BtcLean.Impl.ISA.RV64.EngineWitnessDerKey

/-!
  # The RV64 signature encoding decision with an empty public key

  Signature encoding precedes key parsing. The original flags and
  signature bytes determine which linked branch the caller takes.

  Checked claims:
  * A permitted encoding passes the original empty descriptor to the
    key parser. A strict encoding error reaches the public caller first.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig : List UInt8} {signature : Script.Token} {op : UInt8} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- When the signature prefix passes strict encoding, the nil return
and checked key call preserve the empty second push. -/
theorem DerBranch.parseZeroKey
    (run : DerBranch m flags i signature method t u v z)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (ok : DerFailure.classify signature.data = none) :
    ∃ out, DerKey m flags i signature ⟨op, []⟩ method t u v z out := by
  obtain ⟨y, tail, first⟩ := run.passWithFrame entry parser.signatureFrame ok
  obtain ⟨out, call, trace⟩ := entry.parseKeyAfter parser first
  exact ⟨out, run, ok, ⟨y, tail, first, trace⟩, call⟩

/-- A permitted signature encoding reaches the key parser. When
DERSIG is enabled, the original prefix passes each checked branch. -/
theorem SignatureEncodingFrame.keyCall
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (allowed : flags.derSig = true → DerFailure.classify signature.data = none) :
    ∃ out, KeyParserCall m flags i signature ⟨op, []⟩ method t u out ∧
      (flags.derSig = true →
        ∃ v z, DerKey m flags i signature ⟨op, []⟩ method t u v z out) := by
  cases on : flags.derSig with
  | false =>
    obtain ⟨out, call⟩ := entry.parseKey parser on
    exact ⟨out, call, by simp⟩
  | true =>
    obtain ⟨v, length⟩ := entry.length parser.signatureFrame on
    obtain ⟨z, run⟩ := length.branch on
    obtain ⟨out, result⟩ := run.parseZeroKey entry parser (allowed on)
    exact ⟨out, result.call, fun _ => ⟨v, z, result⟩⟩

/-- The key parser receives the exact pointer and capacity of the
second push, a zero length and the original return link. -/
theorem KeyParserCall.emptyKeyArguments {out : State}
    (call : KeyParserCall m flags i signature ⟨op, []⟩ method t u out)
    (parser : EmptyKeyParserCall m flags i sig signature op s t) :
    out.regs 10 = sliceBase 0xc000 signature.byteSize sig.length op ∧
    out.regs 11 = 0 ∧ out.regs 12 = sliceCapacity signature.byteSize sig.length op ∧
    out.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252 :=
  ⟨call.path.args.1.trans parser.keyWords.1, call.request.length,
    call.path.args.2.2.trans parser.keyWords.2.2, call.request.ret⟩

/-- Under DERSIG, the selected prefix error returns from Execute
before a key service is called, with the original boxed error fields. -/
theorem ReachedCheckSig.derZeroKey {start done : State} {left right : Memory}
    {hash : List UInt8} {fault : DerFailure}
    (check : ReachedCheckSig m flags i sig hash signature ⟨op, []⟩ start done left right a)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a s)
    (parser : EmptyKeyParserCall m flags i sig signature op s t)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (on : flags.derSig = true)
    (bad : DerFailure.classify signature.data = some fault)
    (images : Segment.Installed m
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash) verifierSegments))
    (digest : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (box allocation assignment : Memory) :
    ∃ v final,
      DerExecution m flags i signature method a t u v fault box allocation assignment final ∧
      DerObserved m fault final false := by
  obtain ⟨v, length⟩ := entry.length parser.signatureFrame on
  have code := routeCode digest (verifierText images) (parserData images) (routeExtras images)
  have drop : DropImages permissions live old m :=
    ⟨DigestLayout.reloadIn digest 42 rfl (text 35 rfl (by decide +kernel)),
      DigestLayout.reloadIn digest 18 rfl (text 22 rfl (by decide +kernel)),
      DigestLayout.reloadIn digest 11 rfl (text 18 rfl (by decide +kernel)),
      DigestLayout.reloadIn digest 55 rfl (descriptor 43 rfl (by decide +kernel))⟩
  obtain ⟨z, branch⟩ := length.branch on
  have run := branch.errorEntry bad
  obtain ⟨c, call⟩ := run.requestWithFrame entry drop
  obtain ⟨back, reply⟩ := call.replyWithFrame run entry drop code box
  obtain ⟨y, returned⟩ := reply.rejectWithFrame run entry
  obtain ⟨final, done⟩ :=
    returned.executeWithFrame check verifier parser.signatureFrame entry images digest
      allocation assignment
  exact ⟨v, final, ⟨bad, z, c, back, y, branch, returned, done⟩, done.observed⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
