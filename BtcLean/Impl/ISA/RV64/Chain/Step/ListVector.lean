import BtcLean.Impl.ISA.RV64.Chain.Active.EntryVector
import BtcLean.Impl.ISA.RV64.Chain.Step.Moved

/-!
  # The vector with the next blocks in Core's chain activation on RV64

  Checked claims:
  * `EntryVector.moved`: the vector survives a call of a function that owns other memory.
  * `EntryVector.pushed`: the vector after the store of one more entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {b e : Word} {c cap : Nat} {m heap : Memory}
  {rs news : List (Word × Nat)} {xs : List Word}

/-- The vector survives a call of a function that owns other memory. -/
theorem EntryVector.moved (h : EntryVector p H e b cap xs m) (step : Moved H rs c m heap news)
    (one : ∀ q ∈ rs, Apart q (e, 24)) (two : ∀ q ∈ rs, Apart q (b, 8 * cap)) :
    EntryVector p H e b cap xs heap := by
  have object := step.copy h.taken one
  have block := step.copy h.block two
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := h
  exact ⟨own, step.owned taken one, by rv_fact, by rv_fact, by rv_fact, fit, small, array,
    live.imp id fun ⟨pos, nonzero, live⟩ => ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live
      two⟩, gap, items.copied (copy_head block (by omega))⟩

/-- The vector after the store of one more entry. -/
theorem EntryVector.pushed {v : Word} (h : EntryVector p H e b cap xs m) (space : xs.length < cap)
    (stores : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8), (e + 8#64, 8)] m heap)
    (value : readLE heap (b + BitVec.ofNat 64 (8 * xs.length)) 8 = v)
    (last' : readLE heap (e + 8#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + 1))) :
    EntryVector p H e b cap (xs ++ [v]) heap := by
  have taken := h.block
  obtain ⟨own, object, first, last, edge, fit, small, array, live, gap, items⟩ := h
  have small' : 8 * cap < 2 ^ 63 := by unfold largeLimit at small; omega
  have cell : Part (b + BitVec.ofNat 64 (8 * xs.length), 8) (b, 8 * cap) := part_slice (by omega)
  have field : Part (e + 8#64, 8) (e, 24) := by region
  have step : Since H [] [(b, 8 * cap), (e, 24)] 0 m heap := by
    refine .changes (stores.parts ?_) ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨⟨_, .head _, cell⟩, ⟨_, .tail _ (.head _), field⟩⟩
    · exact ⟨taken, object⟩
  have old (i : Nat) (less : i < xs.length) : Copy m heap (b + BitVec.ofNat 64 (8 * i))
      (b + BitVec.ofNat 64 (8 * i)) 8 := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨slice_apart (by omega) (by omega),
      (gap.mono field).mono_right (part_slice (by omega))⟩)
  have away {o : Word} (part : Part (o, 8) (e, 24)) (off : Apart (e + 8#64, 8) (o, 8)) :
      Copy m heap o o 8 := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(gap.symm.mono cell).mono_right part, off⟩)
  have one := away (o := e) (by region) (by region)
  have two := away (o := e + 16#64) (by region) (by region)
  refine ⟨own, step.owned object, by rv_fact, ?_, by rv_fact, ?_, small, array, live.imp id ?_, gap,
    fun i v' item => ?_⟩
  · rw [last', List.length_append, List.length_singleton]
  · rw [List.length_append, List.length_singleton]
    exact space
  · rintro ⟨pos, nonzero, live⟩
    exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩
  · rcases Nat.lt_or_ge i xs.length with less | more
    · rw [List.getElem?_append_left less] at item
      exact (read_copied (old i less)).trans (items i v' item)
    · rw [List.getElem?_append_right more, List.getElem?_singleton] at item
      split_ifs at item with same
      rw [show i = xs.length by omega, value]
      exact Option.some.inj item

/-- The block of a vector with room for `cap` entries. -/
def vectorBlocks (b : Word) (cap : Nat) : List (Word × Nat) :=
  if cap = 0 then [] else [(b, 8 * cap)]

/-- What is apart from the blocks of the list is apart from the room for the entries. -/
theorem vector_apart {q : Word × Nat} (h : ∀ s ∈ vectorBlocks b cap, Apart q s) :
    Apart q (b, 8 * cap) := by
  rw [vectorBlocks] at h
  split_ifs at h with none
  · subst none
    exact fun x _ hit => absurd hit (Nat.not_lt_zero _)
  · exact h _ (.head _)

end BtcLean.Impl.ISA.RV64.Chain
