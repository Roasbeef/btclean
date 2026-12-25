import BtcLean.Impl.ISA.HeapTrail

/-!
  # Storage work that starts in the middle

  A long routine can count the work of one of its phases from the start of
  that phase. The blocks of the phase are new with respect to its start.

  Checked claims:
  * `HeapWork.nest`: the work before the phase and the work of the phase
    make up the whole work.
  * `HeapWork.beyond`: a step that changes only allowed ranges and blocks of
    the phase keeps the bound of the phase.
  * `HeapTrail.nest`: the blocks of the phase are also new with respect to an
    earlier start.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m heap out : Memory}
  {mine new news rs qs R : List (Word × Nat)} {k j : Nat}

/-- The work of a phase is part of the work of the routine. -/
theorem HeapWork.nest (h : HeapWork H S base m mine k) (g : HeapWork H S m heap new j) :
    HeapWork H S base heap (new ++ mine) j := by
  refine ⟨g.stack, h.keeps.trans g.keeps, fun b mem => ?_, fun b mem x hit taken => ?_,
    fun b mem => ?_, List.pairwise_append.mpr ⟨g.apart, h.apart, fun b mem c mem' x hit hit' => ?_⟩,
    fun b mem => ?_, g.room, fun b n pos old => g.older b n pos (h.older b n pos old)⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact g.live b mem
    · exact g.older b.1 b.2 (h.usable b mem).2 (h.live b mem)
  · rcases List.mem_append.mp mem with mem | mem
    · refine g.fresh b mem x hit (h.keeps x taken (outside_iff.mpr ?_)).2
      exact List.forall_mem_singleton.mpr fun inS => g.away b mem x hit inS
    · exact h.fresh b mem x hit taken
  · rcases List.mem_append.mp mem with mem | mem
    · exact g.away b mem
    · exact h.away b mem
  · exact g.fresh b mem x hit
      (Heap.Owned.hit (r := c) (Heap.block_owned (h.live c mem')) hit')
  · rcases List.mem_append.mp mem with mem | mem
    · exact g.usable b mem
    · exact h.usable b mem

/-- A step may change allowed ranges and blocks of the phase. -/
theorem HeapWork.beyond (g : HeapWork H S m heap new j) (h : H.Keeps R m heap)
    (keep : H.Keeps qs heap out)
    (inside : ∀ q ∈ qs, (∃ r ∈ R, Part q r) ∨ ∃ b ∈ new, Part q b) : H.Keeps R m out := by
  intro x own gap
  have first := h x own gap
  have second := keep x first.2 (outside_iff.mpr fun q mem hit => ?_)
  · exact ⟨second.1.trans first.1, second.2⟩
  · rcases inside q mem with ⟨r, mem', part⟩ | ⟨b, mem', part⟩
    · exact outside_iff.mp gap r mem' (part x hit)
    · exact g.fresh b mem' x (part x hit) own

/-- The new blocks are also new since an earlier start. -/
theorem HeapTrail.nest (h : HeapTrail H rs base m news) (g : HeapWork H S m heap new j)
    (keep : H.Keeps qs m heap) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    HeapTrail H rs base heap (new ++ news) := by
  refine ⟨(h.next keep inside).keeps, fun b mem x hit taken => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · by_contra none
    have gap : Outside rs x := outside_iff.mpr fun r mem hit => none ⟨r, mem, hit⟩
    exact g.fresh b mem x hit (h.keeps x taken gap).2
  · exact h.fresh b mem x hit taken

end BtcLean.Impl.ISA
