import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactThrough

/-!
  # The complete RV64 count encoder for bounded signing lengths

  Each branch starts at the linked symbol. The only service calls
  are the measured SHA writes. The encoder itself runs through the
  last canary comparison and return.

  Checked claims:
  * Every bounded length reaches the same encoder link after writing
    its canonical CompactSize bytes, for every permitted response.
  * There is at least one such execution.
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
variable {script bytes : List UInt8} {ret : Word} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For any count below 2^32, each checked path through the encoder
returns with its exact encoding appended to the input stream. -/
theorem CompactEntry.run (h : CompactEntry bytes n ret s nested)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000) :
    CompactThrough bytes n ret s (fun _ => True) nested := by
  obtain ⟨first, path, live, request, count, ctx⟩ := h.first image size
  refine ⟨h, first, path, request, ?_⟩
  intro u reply
  split
  · rename_i small
    obtain ⟨pc, _, after⟩ := live.returned request reply
    rw [firstLink, ite_eq_left small] at pc
    rw [firstChunk, ite_eq_left small] at after
    obtain ⟨out, finish, post⟩ := h.finish image size after (.inl pc)
    exact ⟨out, finish, post, trivial⟩
  rename_i big
  have large := Nat.le_of_not_lt big
  obtain ⟨second, run, partialState, payload⟩ :=
    h.payload image size live request count (ctx large) large reply
  refine ⟨second, run, payload, ?_⟩
  intro v response
  obtain ⟨pc, _, after⟩ := partialState.returned payload response
  rw [List.append_assoc, join_count large h.width] at after
  have site : v.pc = coreRV64WriteCompactSizeBase + 154 ∨
      v.pc = coreRV64WriteCompactSizeBase + 90 := by
    rw [pc, payloadLink]
    split
    · exact Or.inl rfl
    exact Or.inr rfl
  obtain ⟨out, finish, post⟩ := h.finish image size after (.inr site)
  exact ⟨out, finish, post, trivial⟩

/-- The loaded encoder admits a return to the given link with the
canonical encoding appended after all preceding bytes. -/
theorem CompactEntry.result (h : CompactEntry bytes n ret s nested)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000) :
    ∃ out, CompactPost s ret (bytes ++ CompactSize.encode (UInt64.ofNat n)) out nested := by
  obtain ⟨out, post, _⟩ := (h.run image size).witness
  exact ⟨out, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
