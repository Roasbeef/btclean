import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # Steps after the return of a block

  Checked claims:
  * `Since.after`: a step that returns no block can follow one that does.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {S T gone : List (Word × Nat)} {c d : Nat}
  {m mid heap : Memory}

/-- A later step that returns no block. It may change ranges of the first step
and bytes that were not in use before it. -/
theorem Since.after (h : Since H gone S c m mid) (k : Since H [] T d mid heap)
    (inside : ∀ q ∈ T, (∃ r ∈ S, Part q r) ∨ Unused H m q) : Since H gone S (c + d) m heap := by
  refine ⟨fun x own gap => ?_, fun x own gap => k.used x (h.used x own gap) (by simp [Outside]),
    fun a j pos nonzero live ne =>
      k.blocks a j pos nonzero (h.blocks a j pos nonzero live ne) (by simp), fun j all => ?_⟩
  · have first := h.keeps x own gap
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
    · exact ⟨second.1.trans first.1, second.2⟩
    rcases inside q mem with ⟨r, mem, part⟩ | new
    · exact outside_iff.mp gap r (List.mem_append_right _ mem) (part x hit)
    · exact new x hit own
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

end BtcLean.Impl.ISA.RV64.Chain
