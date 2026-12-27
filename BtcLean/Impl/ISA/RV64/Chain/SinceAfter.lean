import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # Steps after the return of a block

  Checked claims:
  * `Since.after`: a step that returns no block can follow one that does.
  * `handed_tail`: a function whose last call returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend (Data)
open Wide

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

/-- A step in front of one that returns blocks. The later step may also change bytes that
were not in use at the start. -/
theorem Since.front (h : Since H [] S c m mid) (k : Since H gone T d mid heap)
    (inside : ∀ q ∈ T, (∃ r ∈ S, Part q r) ∨ Unused H m q) : Since H gone S (c + d) m heap := by
  have still (x : Word) (own : H.taken m x) : H.taken mid x := h.used x own (by simp [Outside])
  refine ⟨fun x own gap => ?_, fun x own gap => k.used x (still x own) gap,
    fun a j pos nonzero live ne =>
      k.blocks a j pos nonzero (h.blocks a j pos nonzero live (by simp)) ne, fun j all => ?_⟩
  · have first := h.keeps x own fun q mem => gap q (List.mem_append_right _ mem)
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
    · exact ⟨second.1.trans first.1, second.2⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp gap q (List.mem_append_left _ mem) hit
    · rcases inside q mem with ⟨r, mem, part⟩ | new
      · exact outside_iff.mp gap r (List.mem_append_right _ mem) (part x hit)
      · exact new x hit own
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- The end of a function whose last call returns to the caller. -/
theorem handed_tail {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
    {x pc : Word} {out : (Nat → Word) → Memory → Prop} (at_ : x = r 1) (top : u 2 = r 2)
    (kept : Keeps saved u r) (step : Since H [] S c m heap) (ok : out u heap) :
    Leads p lib ⟨x, u, heap⟩ (Handed H ⟨pc, r, m⟩ S out) :=
  .done ⟨⟨at_, top, kept⟩, step.keeps, ok⟩

end BtcLean.Impl.ISA.RV64.Chain
