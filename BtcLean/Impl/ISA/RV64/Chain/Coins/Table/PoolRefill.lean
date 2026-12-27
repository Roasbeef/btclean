import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolGrow
import BtcLean.Impl.ISA.RV64.Chain.OneRange

/-!
# How the memory pool of a coin cache gets a new chunk

Two functions of the table have their own copy of `PoolResource::Allocate`. These lemmas state
the steps of the pool without the registers. `z` is the stack of the allocator function.

Checked claims:

* `PoolHeld.spared`: two stores make the unused end a free cell.
* `PoolHeld.chunked`: a request for a chunk and the stores of its bounds.
* `PoolHeld.linked`: a request for a node of the list of chunks and the stores of its pointers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {P a b g y : Word} {cells free : List (Word × Nat)}
  {rest z : Word × Nat} {links chunks : List (Word × Nat)} {i : Nat} {m mid heap : Memory}

/-- The unused end of `8 * i` bytes at `a` goes to its list. -/
theorem PoolHeld.spared (h : PoolHeld p H P cells free (a, 8 * i) links chunks m) (pos : 0 < i)
    (lt : i < 19) (changes : Changes [headOf P i, (a, 8)] m heap)
    (link : readLE heap a 8 = readLE m (headOf P i).1 8)
    (now : readLE heap (headOf P i).1 8 = a) :
    PoolHeld p H P cells ((a, 8 * i) :: free) (a + BitVec.ofNat 64 (8 * i), 0) links chunks heap ∧
      Since H [] [headOf P i, (a, 8)] 0 m heap ∧ Frozen p m heap := by
  have own := h.cell (.head _)
  have low : Part (a, 8) (a, 8 * i) := .head (by omega)
  have writes : ∀ q ∈ [headOf P i, (a, 8)], Span p.writable q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(h.head_owned lt).write, by simpa using own.1.write.field 0 8 (by omega)⟩
  have mine : ∀ q ∈ [headOf P i, (a, 8)], H.Owned m q.1 q.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨taken_part h.taken (part_slice (by omega)), taken_part own.2 low⟩
  have step := Since.changes changes mine
  refine ⟨h.spare pos lt step ?_ link now, step, changes_frozen changes writes⟩
  simp only [Sparing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨.inl ⟨_, .head _, .refl⟩, .inl ⟨_, by simp, low⟩⟩

/-- The allocator has granted the chunk `b`, and the program has stored its bounds. -/
theorem PoolHeld.chunked (h : PoolHeld p H P cells free rest links chunks m)
    (off : ∀ f ∈ poolParts P links chunks, Apart z f) (grant : H.Grant [z] m mid 262144 b)
    (changes : Changes [(P + 184#64, 16)] mid heap) :
    PoolHeld p H P cells free (b, 262144) links ((b, 262144) :: chunks) heap ∧
      Since H [] [(P + 184#64, 16), z] 5 m heap ∧ Frozen p mid heap ∧
      Unused H m (b, 262144) := by
  have one := Since.grant grant
  have bounds : Part (P + 184#64, 16) (P, 200) := part_slice (o := 184) (by omega)
  have two := one_since changes (taken_part (one.owned h.taken) bounds)
  have step : Since H [] [(P + 184#64, 16), z] 5 m heap :=
    (one.parts (by simp [Part.refl])).trans two (by simp) (by simp [Part.refl])
  have object := h.object
  have new := unused_grant grant
  have still : Frozen p mid heap := one_frozen changes (al := 8) (by region)
  have live := two.blocks b 262144 (by omega) grant.nonzero grant.live (by simp)
  refine ⟨h.chunk step ?_ (grant_owned grant) live grant.nonzero new, step, still, new⟩
  simp only [Sparing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨.inl ⟨_, .head _, .refl⟩, .inr off⟩

/-- The last node of the list of chunks, or the anchor. -/
theorem PoolHeld.last (h : PoolHeld p H P cells free rest links chunks m)
    (tail : readLE m (P + 16#64) 8 = y) :
    Owned p.readable p.writable 8 (y, 8) ∧ H.Owned m y 8 ∧ Apart (y, 8) (P + 184#64, 16) ∧
      ∃ c ∈ (P + 8#64, 24) :: links, Part (y, 8) c := by
  have object := h.object
  rcases h.tail with eq | mem
  · rw [tail] at eq
    subst eq
    exact ⟨by region, taken_part h.taken (part_slice (o := 8) (by omega)),
      (slice_apart (o := 8) (q := 184) (by omega) (by omega)).symm, _, .head _, .head (by omega)⟩
  · rw [tail] at mem
    obtain ⟨own, live, -⟩ := h.blocks _ (List.mem_append_left _ mem)
    have parts := (List.pairwise_cons.mp h.parts).1 _ (List.mem_append_left _ mem)
    exact ⟨by region, taken_part (H.inside _ _ _ live) (.head (by omega)),
      ((parts.mono (part_slice (o := 184) (by omega))).mono_right (.head (by omega))).symm,
      _, .tail _ mem, .head (by omega)⟩

/-- The allocator has granted the node `g`, and the program has put it behind the node `y`. -/
theorem PoolHeld.linked (h : PoolHeld p H P cells free rest links chunks m)
    (off : ∀ f ∈ poolParts P links chunks, Apart z f) (grant : H.Grant [z] m mid 24 g)
    (tail : readLE m (P + 16#64) 8 = y)
    (changes : Changes [(g, 24), (y, 8), (P + 8#64, 24)] mid heap)
    (last : readLE heap (P + 16#64) 8 = g) :
    PoolHeld p H P cells free rest ((g, 24) :: links) chunks heap ∧
      Since H [] [(P + 8#64, 24), (y, 8), z] 1 m heap ∧ Frozen p mid heap ∧
      Unused H m (g, 24) := by
  have object := h.object
  have node := grant_owned grant
  obtain ⟨own, mine, -, inside⟩ := h.last tail
  have one := Since.grant grant
  have fresh := unused_grant grant
  have middle : Part (P + 8#64, 24) (P, 200) := part_slice (o := 8) (by omega)
  have writes : ∀ q ∈ [(g, 24), (y, 8), (P + 8#64, 24)], Span p.writable q.1 q.2 := by
    simpa using ⟨node.write, own.write, by region⟩
  have owned : ∀ q ∈ [(g, 24), (y, 8), (P + 8#64, 24)], H.Owned mid q.1 q.2 := by
    simpa using ⟨Heap.block_owned grant.live, one.owned mine,
      one.owned (taken_part h.taken middle)⟩
  have two := Since.changes changes owned
  have step : Since H [] [(P + 8#64, 24), (y, 8), z] 1 m heap :=
    (one.parts (by simp [Part.refl])).trans two (by simp)
      (by simpa [Part.refl] using .inr fresh)
  have live := two.blocks g 24 (by omega) grant.nonzero grant.live (by simp)
  refine ⟨h.link step ?_ node live grant.nonzero fresh last, step, changes_frozen changes writes,
    fresh⟩
  simp only [Sparing, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨.inl ⟨_, .head _, .refl⟩, .inl ?_, .inr off⟩
  obtain ⟨c, mem, part⟩ := inside
  refine ⟨c, List.mem_append_left _ ?_, part⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · exact .tail _ (.tail _ mem)

/-- The node of the list and the chunk are new. -/
theorem spread_refill (chunk : Unused H m (b, 262144)) (node : Unused H m (g, 24)) :
    Spread H m (poolParts P links chunks)
      (poolParts P ((g, 24) :: links) ((b, 262144) :: chunks)) := by
  intro x own out
  refine outside_iff.mpr fun f mem hit => ?_
  have old (mem : f ∈ poolParts P links chunks) : False := outside_iff.mp out f mem hit
  rcases List.mem_cons.mp mem with rfl | mem
  · exact old (.head _)
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact node x hit own
    · exact old (by simp [poolParts, mem])
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact chunk x hit own
    · exact old (by simp [poolParts, mem])

end BtcLean.Impl.ISA.RV64.Chain
