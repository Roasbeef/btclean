import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterMessagePost

/-!
  # The full RV64 double-hash continuation

  The first Finalize receives the original message. The checked
  Reset and Write consume the resulting 32 bytes in place, before
  the second Finalize overwrites them with the final digest.

  Checked claims:
  * A joint execution exists through the two Finalize calls.
  * A continuation may use every return satisfying the three service calls.
  * The returned digest and caller frame belong to that same execution.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {bytes hash : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)
variable {P Q : State → Prop}


/-- A checked caller reaches a measured Finalize. Every response
starts a continuation from that exact returned state. -/
def FinalThrough (bytes : List UInt8) (ret : Word) (s : State) (next : State → Prop) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ FinalRequest bytes ret call ∧
    ∀ out, FinalReply call out → next out

/-- The postcondition can be strengthened from each actual reply. -/
theorem FinalThrough.extend (h : FinalThrough bytes ret s P)
    (step : ∀ {out}, P out → Q out) : FinalThrough bytes ret s Q := by
  obtain ⟨call, path, req, next⟩ := h
  exact ⟨call, path, req, fun out reply => step (next out reply)⟩

/-- At least one reply reaches the continuation after Finalize. -/
theorem FinalThrough.witness (h : FinalThrough bytes ret s P) : ∃ out, P out := by
  obtain ⟨call, _, _, next⟩ := h
  obtain ⟨out, ok⟩ := finalReply_exists call
  exact ⟨out, next out ok⟩

/-- The digest clear, two measured Finalize calls, intervening
Write and checked return form one continuous execution. -/
def DigestThrough (entry : State) (bytes : List UInt8) (s : State) (next : State → Prop) : Prop :=
  ∃ cleared, ClearPath s cleared ∧
    FinalThrough bytes (coreRV64SignatureHashBase + 766) cleared fun first =>
      WriteThrough [] (sha256 bytes) (coreRV64SignatureHashBase + 782) first fun back =>
        FinalThrough (sha256 bytes) (coreRV64SignatureHashBase + 788) back fun last =>
          Returns permissions last fun out =>
            MessagePost entry out (Script.Sighash.digest bytes) ∧ next out

/-- Extending the returned hash proof preserves each intermediate
request and the original ABI link. -/
theorem DigestThrough.extend (h : DigestThrough entry bytes s P)
    (step : ∀ {out}, MessagePost entry out (Script.Sighash.digest bytes) → P out → Q out) :
    DigestThrough entry bytes s Q := by
  obtain ⟨cleared, path, first⟩ := h
  refine ⟨cleared, path, first.extend ?_⟩
  intro response write
  apply write.extend
  intro back second
  apply second.extend
  rintro last ⟨before, out, run, ret, issue, post, result⟩
  exact ⟨before, out, run, ret, issue, post, step post result⟩

/-- A joint sequence of service responses returns the full double
hash and preserves the complete caller frame above private scratch. -/
theorem DigestThrough.witness (h : DigestThrough entry bytes s P) :
    ∃ out, MessagePost entry out (Script.Sighash.digest bytes) ∧ P out := by
  obtain ⟨_, _, first⟩ := h
  obtain ⟨_, write⟩ := first.witness
  obtain ⟨_, _, _, _, _, second⟩ := write.witness
  obtain ⟨_, _, out, _, _, _, result⟩ := second.witness
  exact ⟨out, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
