import BtcLean.Impl.ISA.RV64.Chain.EraseNodes

/-!
  # Steps of a function that requests and returns blocks

  A block that the program returned can come back from a later request. A new block then has bytes
  that were not in use at the start, or that belonged to a returned block.

  Checked claims:
  * `Unused.anew`: a new block is of this kind.
  * `Since.join`: two steps in a row, where the later one may change such blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {ok : Word → Prop} {H : Heap ok} {G gone W Q : List (Word × Nat)} {c d : Nat}
  {m mid heap : Memory} {b : Word × Nat}

/-- Each byte of the range was not in use, or it belonged to one of the blocks `G`. -/
def Anew (H : Heap ok) (G : List (Word × Nat)) (m : Memory) (b : Word × Nat) : Prop :=
  ∀ x, Hits b x → H.taken m x → ¬Outside G x

/-- A block that is not in use now was not in use at the start, apart from returned blocks. -/
theorem Unused.anew (new : Unused H mid b) (h : Since H G W c m mid) : Anew H G m b :=
  fun x hit own away => new x hit (h.used x own away)

/-- Two steps in a row. -/
theorem Since.join (h : Since H G W c m mid) (k : Since H gone Q d mid heap)
    (sub : ∀ g ∈ gone, g ∈ G) (inside : ∀ q ∈ Q, (∃ r ∈ W, Part q r) ∨ Anew H G m q) :
    Since H G W (c + d) m heap := by
  have less {x : Word} (away : Outside G x) : Outside gone x := fun q mem => away q (sub q mem)
  refine ⟨fun x own gap => ?_, fun x own away => k.used x (h.used x own away) (less away),
    fun a j pos nonzero live ne => k.blocks a j pos nonzero (h.blocks a j pos nonzero live ne)
      fun b mem => ne b (sub b mem), fun j all => ?_⟩
  · have away : Outside G x := fun q mem => gap q (List.mem_append_left _ mem)
    have first := h.keeps x own gap
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
    · exact ⟨second.1.trans first.1, second.2⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (less away) q mem hit
    · rcases inside q mem with ⟨r, mem, part⟩ | new
      · exact outside_iff.mp gap r (List.mem_append_right _ mem) (part x hit)
      · exact new x hit own away
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

end BtcLean.Impl.ISA.RV64.Chain
