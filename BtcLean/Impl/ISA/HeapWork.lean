import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.Ranges

/-!
  # The storage of a routine at work

  A routine owns its part of the stack and the blocks that it has asked
  for and not yet returned. Everything else that was in use when it
  started belongs to its callers.

  Checked claims:
  * The routine may change its stack and its blocks at any time.
  * A request adds a block, resizing replaces one and a release removes
    one.
  * All other bytes that were in use at the start keep their values, and
    all blocks that were live at the start stay live.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)

/-- Since the memory `base` the routine has used the stack range `S` and
now holds the blocks `mine`. At least `k` further requests succeed. -/
structure HeapWork {ok : Word → Prop} (H : Heap ok) (S : Word × Nat) (base m : Memory)
    (mine : List (Word × Nat)) (k : Nat) : Prop where
  /-- The routine owns its stack. -/
  stack : H.Owned m S.1 S.2
  /-- The callers' bytes have their old values. -/
  keeps : H.Keeps [S] base m
  /-- The blocks are live. -/
  live : ∀ b ∈ mine, H.block m b.1 b.2
  /-- They were not in use at the start. -/
  fresh : ∀ b ∈ mine, ∀ x, Hits b x → ¬H.taken base x
  /-- They do not overlap the stack. -/
  away : ∀ b ∈ mine, Apart b S
  /-- They do not overlap each other. -/
  apart : mine.Pairwise Apart
  /-- They can be used, and none is empty. -/
  usable : ∀ b ∈ mine, Span ok b.1 b.2 ∧ 0 < b.2
  /-- Further requests succeed. -/
  room : H.room m k
  /-- The callers' blocks are still live. -/
  older : ∀ b n, 0 < n → H.block base b n → H.block m b n

variable {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m heap : Memory}
  {mine rest rs : List (Word × Nat)} {k n : Nat} {a : Word}

/-- The routine starts with its stack alone. -/
theorem HeapWork.start (stack : H.Owned m S.1 S.2) (room : H.room m k) :
    HeapWork H S m m [] k :=
  ⟨stack, .refl, by simp, by simp, by simp, .nil, by simp, room, fun _ _ _ old => old⟩

/-- The order of the blocks does not matter. -/
theorem HeapWork.perm (h : HeapWork H S base m mine k) (order : mine.Perm rest) :
    HeapWork H S base m rest k :=
  ⟨h.stack, h.keeps, fun b mem => h.live b (order.mem_iff.mpr mem),
    fun b mem => h.fresh b (order.mem_iff.mpr mem), fun b mem => h.away b (order.mem_iff.mpr mem),
    (order.pairwise_iff fun h => h.symm).mp h.apart,
    fun b mem => h.usable b (order.mem_iff.mpr mem), h.room, h.older⟩

/-- A routine may leave some of its blocks out of the account. -/
theorem HeapWork.sub (h : HeapWork H S base m mine k) (part : rest.Sublist mine) :
    HeapWork H S base m rest k :=
  ⟨h.stack, h.keeps, fun b mem => h.live b (part.subset mem),
    fun b mem => h.fresh b (part.subset mem), fun b mem => h.away b (part.subset mem),
    h.apart.sublist part, fun b mem => h.usable b (part.subset mem), h.room, h.older⟩

/-- Fewer requests are needed than the state allows. -/
theorem HeapWork.fewer (h : HeapWork H S base m mine (k + n)) : HeapWork H S base m mine k := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih { h with room := H.room_less m (k + n) h.room }

/-- A bound by parts is a bound by the wholes. -/
theorem Heap.Keeps.parts {qs : List (Word × Nat)} (h : H.Keeps rs m heap)
    (inside : ∀ r ∈ rs, ∃ q ∈ qs, Part r q) : H.Keeps qs m heap := by
  refine fun x own gap => h x own (outside_iff.mpr fun r mem hit => ?_)
  obtain ⟨q, mem', part⟩ := inside r mem
  exact outside_iff.mp gap q mem' (part x hit)

/-- The bytes of a granted block were not in use at any earlier point from
which use was kept. -/
theorem Heap.Grant.since {before : Memory} (g : H.Grant rs m heap n a) {x : Word}
    (h : H.taken before x → H.taken m x) (hit : Hits (a, n) x) : ¬H.taken before x := by
  intro own
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact g.fresh i lt (h own)

/-- An owned range is taken at each of its addresses. -/
theorem Heap.Owned.hit {r : Word × Nat} {x : Word} (h : H.Owned m r.1 r.2) (hit : Hits r x) :
    H.taken m x := by
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact h i lt

/-- The routine owns every range inside its stack or a block. -/
theorem HeapWork.owned (h : HeapWork H S base m mine k) {r : Word × Nat}
    (inside : ∃ q ∈ S :: mine, Part r q) : H.Owned m r.1 r.2 := by
  intro i lt
  obtain ⟨q, mem, part⟩ := inside
  have hit := part _ (hits_offset (a := r.1) lt)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h.stack.hit hit
  · exact (Heap.block_owned (h.live q mem)).hit hit

/-- Changes inside the stack and the blocks are the routine's own. -/
theorem HeapWork.changes (h : HeapWork H S base m mine k) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, ∃ q ∈ S :: mine, Part r q) : HeapWork H S base heap mine k := by
  obtain ⟨taken, block, room⟩ := Heap.same keep fun r mem => h.owned (inside r mem)
  refine ⟨fun i lt => taken ▸ h.stack i lt, fun x own gap => ?_,
    fun b mem => block ▸ h.live b mem, h.fresh, h.away, h.apart, h.usable, room ▸ h.room,
    fun b n pos old => block ▸ h.older b n pos old⟩
  have old := h.keeps x own gap
  refine ⟨(keep x (outside_iff.mpr fun r mem hit => ?_)).trans old.1, taken ▸ old.2⟩
  obtain ⟨q, mem', part⟩ := inside r mem
  rcases List.mem_cons.mp mem' with rfl | mem'
  · exact outside_iff.mp gap _ List.mem_cons_self (part x hit)
  · exact h.fresh q mem' x (part x hit) own

/-- A byte in use at the start is still in use. -/
theorem HeapWork.old (h : HeapWork H S base m mine k) {x : Word} (own : H.taken base x) :
    H.taken m x := by
  by_cases hit : Hits S x
  · exact h.stack.hit hit
  · exact (h.keeps x own (outside_iff.mpr (by simpa using hit))).2

/-- A block of the routine was not live at the start. -/
theorem HeapWork.own_block (h : HeapWork H S base m mine k) {b : Word × Nat} (mem : b ∈ mine)
    {c : Word} {j : Nat} (pos : 0 < j) (old : H.block base c j) : c ≠ b.1 := by
  rintro rfl
  have own := Heap.block_owned old 0 pos
  exact h.fresh b mem _ (hits_offset (h.usable b mem).2) own

/-- A small request needs one more unit of the room. -/
theorem HeapWork.small (h : HeapWork H S base m mine (k + 1)) (le : n ≤ 57344) :
    HeapWork H S base m mine (k + units n) := by
  rwa [units_one le]

/-- A request adds its block. -/
theorem HeapWork.grant (h : HeapWork H S base m mine (k + units n))
    (g : H.Grant rs m heap n a) (inside : ∀ r ∈ rs, Part r S) (pos : 0 < n) :
    HeapWork H S base heap ((a, n) :: mine) k := by
  have free x (hit : Hits (a, n) x) : ¬H.taken m x := by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact g.fresh i lt
  refine ⟨fun i lt => g.taken _ (h.stack i lt), ?_, ?_, ?_, ?_, ?_, ?_, g.room _ h.room,
    fun b j pos old => g.blocks _ _ (h.older b j pos old)⟩
  · intro x own gap
    have old := h.keeps x own gap
    exact ⟨(g.kept x old.2 (outside_iff.mpr fun r mem hit =>
      outside_iff.mp gap S List.mem_cons_self (inside r mem x hit))).trans old.1,
      g.taken x old.2⟩
  · exact List.forall_mem_cons.mpr ⟨g.live, fun b mem => g.blocks _ _ (h.live b mem)⟩
  · exact List.forall_mem_cons.mpr ⟨fun x hit own => free x hit (h.old own), h.fresh⟩
  · exact List.forall_mem_cons.mpr ⟨fun x hit own => free x hit (h.stack.hit own), h.away⟩
  · exact List.pairwise_cons.mpr ⟨fun b mem x hit own =>
      free x hit ((Heap.block_owned (h.live b mem)).hit own), h.apart⟩
  · exact List.forall_mem_cons.mpr ⟨⟨g.span, pos⟩, h.usable⟩

/-- Distinct blocks have distinct addresses. -/
private theorem starts {b c : Word × Nat} (h : Apart b c) (pb : 0 < b.2) (pc : 0 < c.2) :
    c.1 ≠ b.1 := by
  intro eq
  refine h b.1 ?_ ?_ <;> simpa [Hits, eq]

/-- A release removes its block. -/
theorem HeapWork.release (h : HeapWork H S base m ((a, n) :: mine) k)
    (g : H.Release rs m heap a n) (inside : ∀ r ∈ rs, Part r S) :
    HeapWork H S base heap mine k := by
  have first := List.pairwise_cons.mp h.apart
  have pos := (h.usable _ List.mem_cons_self).2
  refine ⟨fun i lt => ?_, ?_, ?_, fun b mem => h.fresh b (List.mem_cons_of_mem _ mem),
    fun b mem => h.away b (List.mem_cons_of_mem _ mem), first.2,
    fun b mem => h.usable b (List.mem_cons_of_mem _ mem), g.room _ h.room, fun b j pos old =>
    g.blocks _ _ (h.older b j pos old) (h.own_block List.mem_cons_self pos old)⟩
  · exact g.taken _ (h.stack i lt) (not_lt.mp fun hit =>
      h.away _ List.mem_cons_self _ hit (hits_offset (a := S.1) lt))
  · intro x own gap
    have old := h.keeps x own gap
    have out : ¬Hits (a, n) x := fun hit => h.fresh _ List.mem_cons_self x hit own
    refine ⟨(g.kept x old.2 (outside_iff.mpr ?_)).trans old.1, g.taken x old.2 (not_lt.mp out)⟩
    exact List.forall_mem_cons.mpr ⟨out, fun r mem hit =>
      outside_iff.mp gap S List.mem_cons_self (inside r mem x hit)⟩
  · exact fun b mem => g.blocks _ _ (h.live b (List.mem_cons_of_mem _ mem))
      (starts (first.1 b mem) pos (h.usable b (List.mem_cons_of_mem _ mem)).2)

/-- Resizing replaces a block. -/
theorem HeapWork.regrant {b : Word} {j : Nat} (h : HeapWork H S base m ((b, j) :: mine) (k + 1))
    (g : H.Regrant rs m heap b j n a) (inside : ∀ r ∈ rs, Part r S) (pos : 0 < n) :
    HeapWork H S base heap ((a, n) :: mine) k := by
  have first := List.pairwise_cons.mp h.apart
  have old x (hit : Hits (a, n) x) (own : H.taken m x) : Hits (b, j) x := by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact g.fresh i lt own
  refine ⟨fun i lt => ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.room _ h.room, fun c i pos old =>
    g.blocks _ _ (h.older c i pos old) (h.own_block List.mem_cons_self pos old)⟩
  · exact g.taken _ (h.stack i lt) (not_lt.mp fun hit =>
      h.away _ List.mem_cons_self _ hit (hits_offset (a := S.1) lt))
  · intro x own gap
    have before := h.keeps x own gap
    have out : ¬Hits (b, j) x := fun hit => h.fresh _ List.mem_cons_self x hit own
    refine ⟨(g.kept x before.2 (outside_iff.mpr ?_)).trans before.1,
      g.taken x before.2 (not_lt.mp out)⟩
    exact List.forall_mem_cons.mpr ⟨out, fun r mem hit =>
      outside_iff.mp gap S List.mem_cons_self (inside r mem x hit)⟩
  · exact List.forall_mem_cons.mpr ⟨g.live, fun c mem => g.blocks _ _
      (h.live c (List.mem_cons_of_mem _ mem))
      (starts (first.1 c mem) (h.usable _ List.mem_cons_self).2
        (h.usable c (List.mem_cons_of_mem _ mem)).2)⟩
  · exact List.forall_mem_cons.mpr ⟨fun x hit own =>
      h.fresh _ List.mem_cons_self x (old x hit (h.old own)) own,
      fun c mem => h.fresh c (List.mem_cons_of_mem _ mem)⟩
  · exact List.forall_mem_cons.mpr ⟨fun x hit own =>
      h.away _ List.mem_cons_self x (old x hit (h.stack.hit own)) own,
      fun c mem => h.away c (List.mem_cons_of_mem _ mem)⟩
  · exact List.pairwise_cons.mpr ⟨fun c mem x hit own =>
      first.1 c mem x (old x hit ((Heap.block_owned
        (h.live c (List.mem_cons_of_mem _ mem))).hit own)) own, first.2⟩
  · refine List.forall_mem_cons.mpr ⟨⟨⟨g.fits.le, ?_⟩, pos⟩,
      fun c mem => h.usable c (List.mem_cons_of_mem _ mem)⟩
    intro i lt
    change ok (a + word i)
    by_cases own : H.taken m (a + word i)
    · obtain ⟨o, lt', eq⟩ := (old (a + word i) (hits_offset lt) own).offset
      exact eq ▸ (h.usable _ List.mem_cons_self).1.2 o lt'
    · exact H.usable m _ own

/-- A caller's range outside the stack reads back its old value. -/
theorem HeapWork.read (h : HeapWork H S base m mine k) (own : H.Owned base a n)
    (gap : DisjointRead S.1 S.2 a n) : readLE m a n = readLE base a n :=
  h.keeps.read own (.single gap)

/-- So does a caller's byte string. -/
theorem HeapWork.argument (h : HeapWork H S base m mine k) {len : Word}
    (own : H.Owned base a len.toNat) (gap : DisjointRead S.1 S.2 a len.toNat) :
    ShaReply.argument m a len = ShaReply.argument base a len :=
  h.keeps.argument own (.single gap)

/-- A caller's range overlaps none of the routine's blocks. -/
theorem HeapWork.foreign (h : HeapWork H S base m mine k) {r b : Word × Nat}
    (own : H.Owned base r.1 r.2) (mem : b ∈ mine) : Apart b r :=
  fun x hit other => h.fresh b mem x hit (own.hit other)

end BtcLean.Impl.ISA
