import BtcLean.Impl.ISA.X86.EngineWitnessDerExecution
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyFrame
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyLength

/-!
  # The x86-64 DER error return when the public key is empty

  The encoding call runs before the key parser. A failing signature
  therefore returns the precise DER error through the original frames,
  without requiring any readable byte from the public-key slice.

  Checked claims:
  * Every DERSIG failure selected by the actual prefix reaches the
    original Execute caller with its concrete error and a false verdict.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature : Script.Token} {op method : UInt8}
  {m left right : Memory} {a s t u start done : State} {flags : Script.Flags}
  {sig hash : List UInt8} {fault : DerFailure}

/-- With the DERSIG bit set, a classified prefix error reaches the
public Execute caller through the same empty-key parser and verifier. -/
theorem ReachedCheckSig.derZeroKey
    (check : ReachedCheckSig m sig hash signature ⟨op, []⟩ start done left right a)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a s)
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method)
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
  obtain ⟨v, length⟩ := entry.length on
  have frame := entry.returnFrame
  have code := routeCode digest (parserData images) (routeExtras images)
  obtain ⟨z, branch⟩ := length.branch on
  have run := branch.errorEntryWithFrame frame bad
  obtain ⟨c, call⟩ := run.requestWithFrame frame
  obtain ⟨back, reply⟩ :=
    call.replyWithFrame run frame (DigestLayout.dropCodeIn digest) code box
  obtain ⟨y, returned⟩ := reply.rejectWithFrame run frame
  obtain ⟨final, done⟩ :=
    returned.executeWithFrame check verifier entry.parser.returnFrame frame images digest
      allocation assignment
  exact ⟨v, final, ⟨bad, z, c, back, y, branch, returned, done⟩, done.observed⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
