import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.WideCounts

/-!
  # The list of the chunks of a memory pool in Core

  The pool of a coin view keeps its chunks in a ring of nodes with 24 bytes: the next node, the
  node before and the address of the chunk.

  Checked claims:
  * `ChunkWalk.past`: the list survives a step outside its nodes.
  * `ChunkWalk.suffix`: the end of the list is a list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The nodes of the list. A chunk has a node and a range. -/
abbrev chunkNodes (cs : List (Word × (Word × Nat))) : List (Word × Nat) := cs.map fun c => (c.1, 24)

/-- The nodes and the chunks. -/
abbrev chunkParts (cs : List (Word × (Word × Nat))) : List (Word × Nat) :=
  cs.flatMap fun c => [(c.1, 24), c.2]

/-- The nodes from `a` to the head of the ring at `top` lead to the chunks `cs`. -/
def ChunkWalk (p : Permissions) (H : Heap (Data p)) (m : Memory) (top : Word) :
    Word → List (Word × (Word × Nat)) → Prop
  | a, [] => a = top
  | a, c :: cs => a = c.1 ∧ c.1 ≠ top ∧ c.1 ≠ 0#64 ∧ Owned p.readable p.writable 8 (c.1, 24) ∧
      H.block m c.1 24 ∧ readLE m (c.1 + 16#64) 8 = c.2.1 ∧
        ChunkWalk p H m top (readLE m c.1 8) cs

variable {p : Permissions} {H : Heap (Data p)} {m heap : Memory} {top a : Word} {n : Nat}
  {cs ds : List (Word × (Word × Nat))} {gone S : List (Word × Nat)}

/-- The list survives a step outside its nodes. -/
theorem ChunkWalk.past (h : ChunkWalk p H m top a cs) (step : Since H gone S n m heap)
    (some : ∀ b ∈ gone, 0 < b.2) (gap : ∀ c ∈ cs, ∀ q ∈ gone ++ S, Apart q (c.1, 24)) :
    ChunkWalk p H heap top a cs := by
  induction cs generalizing a with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨at_, other, nonzero, own, live, chunk, rest⟩ := h
    have copy : Copy m heap c.1 c.1 24 := fun j lt =>
      step.keeps.byte (Heap.block_owned live) (fun q mem => (gap c (.head _) q mem).reads) lt
    have link : readLE heap c.1 8 = readLE m c.1 8 := by rv_fact
    refine ⟨at_, other, nonzero, own, step.blocks _ _ (by decide) nonzero live fun b mem => ?_,
      by rv_fact, ?_⟩
    · exact (apart_ne (gap c (.head _) b (List.mem_append_left _ mem)) (some b mem)
        (by decide)).symm
    · rw [link]
      exact ih rest fun d mem => gap d (.tail _ mem)

/-- The end of the list is a list. -/
theorem ChunkWalk.suffix (h : ChunkWalk p H m top a (ds ++ cs)) :
    ∃ b, ChunkWalk p H m top b cs := by
  induction ds generalizing a with
  | nil => exact ⟨a, h⟩
  | cons d ds ih => exact ih h.2.2.2.2.2.2

end BtcLean.Impl.ISA.RV64.Chain
