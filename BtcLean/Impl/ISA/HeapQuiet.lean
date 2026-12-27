import BtcLean.Impl.ISA.HeapTrail

/-!
  # A call that keeps the blocks

  Some library functions change only their own records. They neither take a
  request nor touch a block of the program.

  Checked claims:
  * After such a call a routine has the same blocks and as many requests.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- Only the ranges in `rs` and bytes that were not taken can change. The
blocks stay live and no request is lost. -/
structure Heap.Quiet {ok : Word → Prop} (H : Heap ok) (rs : List (Word × Nat))
    (m heap : Memory) : Prop where
  /-- Taken bytes outside the listed ranges keep their values. -/
  kept : ∀ x, H.taken m x → Outside rs x → heap x = m x
  /-- Taken bytes stay taken. -/
  taken : ∀ x, H.taken m x → H.taken heap x
  /-- The blocks stay live. -/
  blocks : ∀ b k, H.block m b k → H.block heap b k
  /-- No remaining request is lost. -/
  room : ∀ k, H.room m k → H.room heap k

variable {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m heap start : Memory}
  {mine news rs qs : List (Word × Nat)} {k : Nat}

/-- The program's bytes outside the ranges keep their values. -/
theorem Heap.Quiet.keeps (h : H.Quiet rs m heap) : H.Keeps rs m heap :=
  fun x own gap => ⟨h.kept x own gap, h.taken x own⟩

/-- So is no change at all. -/
theorem Heap.Quiet.refl : H.Quiet rs m m :=
  ⟨fun _ _ _ => rfl, fun _ own => own, fun _ _ live => live, fun _ more => more⟩

/-- Two quiet stretches in a row. -/
theorem Heap.Quiet.trans {out : Memory} (h : H.Quiet rs m heap) (q : H.Quiet rs heap out) :
    H.Quiet rs m out :=
  ⟨fun x mine gap => (q.kept x (h.taken x mine) gap).trans (h.kept x mine gap),
    fun x mine => q.taken x (h.taken x mine), fun b k live => q.blocks b k (h.blocks b k live),
    fun k more => q.room k (h.room k more)⟩

/-- Changes to owned bytes are such a step. -/
theorem Heap.Quiet.changes (keep : Changes rs m heap) (own : ∀ r ∈ rs, H.Owned m r.1 r.2) :
    H.Quiet rs m heap := by
  obtain ⟨taken, block, room⟩ := Heap.same keep own
  exact ⟨fun x _ gap => keep x gap, fun x mine => taken ▸ mine, fun b k live => block ▸ live,
    fun k more => room ▸ more⟩

/-- The routine keeps its account. -/
theorem HeapWork.quiet (h : HeapWork H S base m mine k) (q : H.Quiet rs m heap)
    (inside : ∀ r ∈ rs, Part r S) : HeapWork H S base heap mine k := by
  refine ⟨fun i lt => q.taken _ (h.stack i lt), fun x own gap => ?_,
    fun b mem => q.blocks _ _ (h.live b mem), h.fresh, h.away, h.apart, h.usable, q.room _ h.room,
    fun b n pos old => q.blocks _ _ (h.older b n pos old)⟩
  have old := h.keeps x own gap
  exact ⟨(q.kept x old.2 (outside_iff.mpr fun r mem hit =>
    outside_iff.mp gap S List.mem_cons_self (inside r mem x hit))).trans old.1, q.taken x old.2⟩

/-- So does its caller. -/
theorem HeapTrail.quiet (h : HeapTrail H rs start m news) (q : H.Quiet qs m heap)
    (inside : ∀ r ∈ qs, ∃ z ∈ rs, Part r z) : HeapTrail H rs start heap news :=
  h.next q.keeps fun r mem =>
    have ⟨z, own, part⟩ := inside r mem
    ⟨z, List.mem_append_left _ own, part⟩

end BtcLean.Impl.ISA
