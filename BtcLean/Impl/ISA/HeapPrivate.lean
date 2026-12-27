import BtcLean.Impl.ISA.HeapQuiet

/-!
  # Ranges that no caller relies on

  Core's signature cache has a lock and marks for the entries that were used.
  A lookup writes both. No code that calls the lookup reads them, and the
  allocator does not hand them out.

  Checked claims:
  * `Heap.Private.quiet`: a call that writes such ranges and bytes of the
    program keeps all blocks. No taken byte outside the program's ranges
    changes.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {rs ws : List (Word × Nat)}

/-- No byte of the ranges counts as taken, and their contents say nothing
about the allocator. -/
structure Heap.Private (H : Heap ok) (ws : List (Word × Nat)) : Prop where
  /-- A taken byte lies outside the ranges. -/
  free : ∀ m x, H.taken m x → Outside ws x
  /-- Their contents do not decide which bytes are taken. -/
  taken_eq : ∀ m heap, Changes ws m heap → H.taken heap = H.taken m
  /-- Nor which blocks are live. -/
  block_eq : ∀ m heap, Changes ws m heap → H.block heap = H.block m
  /-- Nor the number of further requests. -/
  room_eq : ∀ m heap, Changes ws m heap → H.room heap = H.room m

/-- An empty list of ranges. -/
theorem Heap.private_nil : H.Private [] :=
  have same {m heap : Memory} (h : Changes [] m heap) : heap = m :=
    funext fun x => h x (by simp [Outside])
  ⟨by simp [Outside], fun _ _ h => by rw [same h], fun _ _ h => by rw [same h],
    fun _ _ h => by rw [same h]⟩

/-- An owned range overlaps none of them. -/
theorem Heap.Private.apart (h : H.Private ws) {r w : Word × Nat} (own : H.Owned m r.1 r.2)
    (mem : w ∈ ws) : Apart w r := fun x hit other =>
  outside_iff.mp (h.free m x (own.hit other)) w mem hit

/-- The ranges can be used. -/
theorem Heap.Private.usable (h : H.Private ws) {w : Word × Nat} (mem : w ∈ ws) {x : Word}
    (hit : Hits w x) : ok x :=
  H.usable (fun _ => 0) x fun own => outside_iff.mp (h.free _ x own) w mem hit

/-- A step that also writes private ranges keeps the blocks, and no taken byte
outside the other ranges changes. -/
theorem Heap.Private.quiet (h : H.Private ws) (keep : Changes (rs ++ ws) m heap)
    (own : ∀ r ∈ rs, H.Owned m r.1 r.2) : H.Quiet rs m heap := by
  classical
  let mid : Memory := fun x => if Outside ws x then heap x else m x
  have one : Changes rs m mid := fun x gap => by
    by_cases out : Outside ws x
    · refine (ite_eq_left out).trans (keep x fun r mem => ?_)
      exact (List.mem_append.mp mem).elim (gap r) (out r)
    · exact ite_eq_right out
  have two : Changes ws mid heap := fun x gap => (ite_eq_left gap).symm
  have q := Heap.Quiet.changes one own
  have taken := h.taken_eq mid heap two
  have block := h.block_eq mid heap two
  have room := h.room_eq mid heap two
  exact ⟨fun x mine gap => (two x (h.free mid x (q.taken x mine))).trans (q.kept x mine gap),
    fun x mine => taken ▸ q.taken x mine, fun b k live => block ▸ q.blocks b k live,
    fun k more => room ▸ q.room k more⟩

end BtcLean.Impl.ISA
