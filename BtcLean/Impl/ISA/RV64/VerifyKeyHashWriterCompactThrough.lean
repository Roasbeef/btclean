import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactPost

/-!
  # The linked CompactSize path for every SHA reply

  A short count uses exactly one service call. Every other bounded
  count uses two. Each call owns its own return state, volatile
  registers and scratch. The continuation starts after the checked
  encoder epilogue.

  Checked claims:
  * Every path supplies at least one return state to the caller.
  * A continuation can use the measured result on every return.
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

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}
variable {P Q : State → Prop}

/-- The checked final steps begin at the actual last SHA response
and end at a return to the caller with the exact encoding appended. -/
def CompactExit (nested : Bool) (bytes : List UInt8) (n : Nat) (ret : Word)
    (entry last : State) (next : State → Prop) : Prop :=
  ∃ out, CheckedTrace permissions last out ∧
    CompactPost entry ret (bytes ++ CompactSize.encode (UInt64.ofNat n)) out nested ∧ next out

/-- The first Write request and every response continue through the
optional second request to the linked encoder return. -/
def CompactThrough (bytes : List UInt8) (n : Nat) (ret : Word)
    (s : State) (next : State → Prop) (nested : Bool := false) : Prop :=
  CompactEntry bytes n ret s nested ∧
  ∃ first, CheckedTrace permissions s first ∧ Request bytes (firstChunk n) (firstLink n) first ∧
    ∀ u, Reply first u →
      if n < 253 then CompactExit nested bytes n ret s u next
      else ∃ second, CheckedTrace permissions u second ∧
        Request (bytes ++ firstChunk n) (payloadChunk n) (payloadLink n) second ∧
        ∀ v, Reply second v → CompactExit nested bytes n ret s v next

/-- The actual request always admits a reply and a checked return.
A larger count admits both replies in order. -/
theorem CompactThrough.witness (h : CompactThrough bytes n ret s P nested) :
    ∃ out, CompactPost s ret (bytes ++ CompactSize.encode (UInt64.ofNat n)) out nested ∧ P out := by
  obtain ⟨_, first, _, _, next⟩ := h
  obtain ⟨u, ok⟩ := reply_exists first
  specialize next u ok
  split at next
  · obtain ⟨out, _, post⟩ := next
    exact ⟨out, post⟩
  obtain ⟨second, _, _, after⟩ := next
  obtain ⟨v, reply⟩ := reply_exists second
  obtain ⟨out, _, post⟩ := after v reply
  exact ⟨out, post⟩

/-- Extending the caller after each return keeps both nested requests
and the links between their actual incoming and outgoing states. -/
theorem CompactThrough.extend (h : CompactThrough bytes n ret s P nested)
    (step : ∀ {out}, CompactPost s ret (bytes ++ CompactSize.encode (UInt64.ofNat n)) out nested →
      P out → Q out) : CompactThrough bytes n ret s Q nested := by
  have finish {last : State} (exit : CompactExit nested bytes n ret s last P) :
      CompactExit nested bytes n ret s last Q := by
    obtain ⟨out, path, post, result⟩ := exit
    exact ⟨out, path, post, step post result⟩
  obtain ⟨entry, first, path, request, next⟩ := h
  refine ⟨entry, first, path, request, ?_⟩
  intro u reply
  specialize next u reply
  split
  · exact finish (by simpa only [ite_eq_left (by assumption : n < 253)] using next)
  rw [ite_eq_right (by assumption)] at next
  obtain ⟨second, run, call, after⟩ := next
  exact ⟨second, run, call, fun v response => finish (after v response)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
