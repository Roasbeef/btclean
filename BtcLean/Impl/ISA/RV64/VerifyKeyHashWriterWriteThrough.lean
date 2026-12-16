import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputRequest

/-!
  # One checked caller path through an RV64 SHA write

  The path starts at the preceding continuation. Its last state
  determines the request and every response starts from that state.
  This joins adjacent writes without assuming that scratch survives.

  Checked claims:
  * Every path admits an actual call and response.
  * A continuation can retain the request, response and checked trace.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize

variable {chunk : List UInt8} {ret : Word} {P Q : State → Prop}

/-- A checked path reaches Write with the specified bytes. The
continuation must hold for every permitted outcome of that call. -/
def WriteThrough (bytes chunk : List UInt8) (ret : Word) (s : State)
    (next : State → Prop) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ Request bytes chunk ret call ∧
    ∀ out, Reply call out → next out

/-- The actual write request and a concrete permitted response
reach a state satisfying the continuation. -/
theorem WriteThrough.witness (h : WriteThrough bytes chunk ret s P) :
    ∃ call out, CheckedTrace permissions s call ∧ Request bytes chunk ret call ∧
      Reply call out ∧ P out := by
  obtain ⟨call, path, request, next⟩ := h
  obtain ⟨out, reply⟩ := reply_exists call
  exact ⟨call, out, path, request, reply, next out reply⟩

/-- A proof from each response extends the same write path. -/
theorem WriteThrough.extend (h : WriteThrough bytes chunk ret s P)
    (step : ∀ {out}, P out → Q out) : WriteThrough bytes chunk ret s Q := by
  obtain ⟨call, path, request, next⟩ := h
  exact ⟨call, path, request, fun out reply => step (next out reply)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
