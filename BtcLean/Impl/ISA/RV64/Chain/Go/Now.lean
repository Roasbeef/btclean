import BtcLean.Impl.ISA.RV64.Chain.Go.Activation

/-!
  # The state in the middle of a Go function

  Between two calls a function writes to its frame, to the ranges that its
  caller gave it and to the objects that it has allocated. The predicate
  `Now` says that the run is in such a state. It names the ranges by lists:

  * `w`: the function may write them.
  * `l`: calls leave them alone.
  * `n`: the function has allocated them.

  Checked claims:
  * Writes to ranges of `w` keep the state.
  * A new object joins all three lists. It meets no range that was in `l`.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The function `A` is running with the stack pointer `sp`. There are
`depth` bytes of stack below it, and `k` of its cost is left. -/
structure Now (G : Program) (S : Given) (A : Activation) (sp : Word) (depth : Nat)
    (w l n : List (Word × Nat)) (k : Nat) (m : Memory) : Prop where
  /-- The runtime can serve calls. -/
  world : World G S m
  /-- It could do so from the start. -/
  first : World G S A.mem
  /-- There is enough stack. -/
  stack : Stack G S sp depth
  /-- The stack grows down. -/
  under : sp.toNat ≤ A.base.toNat
  /-- The program may write these ranges. -/
  able : ∀ r ∈ w, Able G S r
  /-- Calls leave these ranges alone. -/
  held : ∀ r ∈ l, Held G sp m r
  /-- The caller does not rely on the ranges that the function writes. -/
  mine : ∀ r ∈ w, ∀ x, Hits r x → G.heap.Safe A.base A.mem x → ¬Outside A.writes x
  /-- These ranges are new. -/
  made : ∀ r ∈ n, Fresh G A.mem m [] r
  /-- Bytes in use stay in use. -/
  live : ∀ x, G.heap.live A.mem x → G.heap.live m x
  /-- The heap still has room for the rest. -/
  room : G.heap.room A.mem + k ≤ G.heap.room m + A.cost
  /-- The heap had enough room from the start. -/
  enough : A.cost ≤ G.heap.room A.mem
  /-- Everything else in use is unchanged. -/
  kept : ∀ x, G.heap.Safe A.base A.mem x → Outside A.writes x → m x = A.mem x

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth d k k' : Nat}
  {w l n w' l' n' old : List (Word × Nat)} {m m' : Memory} {r : Word × Nat}

/-- Writes to the listed ranges keep the state. -/
theorem Now.stores (h : Now G S A sp depth w l n k m) (stores : Changes w m m') :
    Now G S A sp depth w l n k m' where
  world := h.world.stores h.able stores
  first := h.first
  stack := h.stack
  under := h.under
  able := h.able
  held r mem := (h.held r mem).grown fun x => by rw [live_same h.able stores]; exact id
  mine := h.mine
  made r mem x hit := by
    obtain ⟨one, two, three, four⟩ := h.made r mem x hit
    exact ⟨one, two, by rwa [live_same h.able stores], four⟩
  live x := by rw [live_same h.able stores]; exact h.live x
  room := by rw [room_same h.able stores]; exact h.room
  enough := h.enough
  kept x safe off := (stores x (outside_iff.mpr fun r mem hit => h.mine r mem x hit safe off)).trans
    (h.kept x safe off)

/-- The inputs do not meet the ranges that the function writes. -/
theorem Now.skirts (h : Now G S A sp depth w l n k m) : Skirts S.I w := fun r mem x own hit =>
  (h.able r mem x hit).2.2 own

/-- Fewer ranges, less stack and less cost. -/
theorem Now.less (h : Now G S A sp depth w l n k m) (sub_w : Covered w' w) (sub_l : Covered l' l)
    (sub_n : Covered n' n) (deep : d ≤ depth) (le : k' ≤ k) : Now G S A sp d w' l' n' k' m where
  world := h.world
  first := h.first
  stack := h.stack.less deep
  under := h.under
  able r mem := by obtain ⟨q, at_, part⟩ := sub_w r mem; exact (h.able q at_).part part
  held r mem := by obtain ⟨q, at_, part⟩ := sub_l r mem; exact (h.held q at_).part part
  mine r mem x hit := by
    obtain ⟨q, at_, part⟩ := sub_w r mem
    exact h.mine q at_ x (part x hit)
  made r mem := by obtain ⟨q, at_, part⟩ := sub_n r mem; exact (h.made q at_).part part
  live := h.live
  room := by have := h.room; omega
  enough := h.enough
  kept := h.kept

/-- A new range joins the lists. The memory `m` is the one before the call
that has created it. The call may have reused other objects of the function
as storage. -/
theorem Now.grow (was : Now G S A sp depth w l n k m) (now : Now G S A sp depth w' l' n' k' m')
    (fresh : Fresh G m m' old r) (own : Covered old n) :
    Now G S A sp depth (r :: w') (r :: l') (r :: n') k' m' := by
  have free x (hit : Hits r x) : ¬G.heap.live A.mem x := fun live => by
    obtain ⟨o, mem, other⟩ := (fresh x hit).2.2.2 (was.live x live)
    obtain ⟨q, at_, part⟩ := own o mem
    obtain ⟨_, bad, _⟩ := (was.made q at_ x (part x other)).2.2.2 live
    cases bad
  exact { now with
    able := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(fresh x hit).1, (fresh x hit).2.1,
      fun input => free x hit (now.first.live x input)⟩, now.able⟩
    held := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(fresh x hit).2.2.1, (fresh x hit).2.1, by
      by_contra! both
      exact free x hit (now.first.stack x (by omega) (by have := now.stack.high; omega))⟩,
      now.held⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe _ => free x hit safe.live, now.mine⟩
    made := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(fresh x hit).1, (fresh x hit).2.1,
      (fresh x hit).2.2.1, fun live => absurd live (free x hit)⟩, now.made⟩ }

/-- An empty range joins all lists. Go code has nil slices of this kind. -/
theorem Now.empty (h : Now G S A sp depth w l n k m) (a : Word) :
    Now G S A sp depth ((a, 0) :: w) ((a, 0) :: l) ((a, 0) :: n) k m :=
  .grow (old := []) h h (fun _ hit => absurd hit (Nat.not_lt_zero _)) fun _ mem => by cases mem

/-- A range that a call may have taken from the storage of the caller joins
the first two lists. -/
theorem Now.join (was : Now G S A sp depth w l n k m) (now : Now G S A sp depth w' l' n' k' m')
    (fresh : Fresh G m m' old r) (own : Covered old w) (use : Covered old l) :
    Now G S A sp depth (r :: w') (r :: l') n' k' m' := by
  have free x (hit : Hits r x) (live : G.heap.live m x) :
      (∃ q ∈ w, Hits q x) ∧ ∃ q ∈ l, Hits q x := by
    obtain ⟨o, mem, other⟩ := (fresh x hit).2.2.2 live
    obtain ⟨q, one, part⟩ := own o mem
    obtain ⟨u, two, part'⟩ := use o mem
    exact ⟨⟨q, one, part x other⟩, u, two, part' x other⟩
  exact { now with
    able := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(fresh x hit).1, (fresh x hit).2.1,
      fun input => by
        obtain ⟨⟨q, mem, other⟩, _⟩ := free x hit (was.world.live x input)
        exact (was.able q mem x other).2.2 input⟩, now.able⟩
    held := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(fresh x hit).2.2.1, (fresh x hit).2.1, by
      by_contra! both
      obtain ⟨_, q, mem, other⟩ := free x hit
        (was.world.stack x (by omega) (by have := now.stack.high; omega))
      have := (was.held q mem x other).high
      omega⟩, now.held⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe => by
      obtain ⟨⟨q, mem, other⟩, _⟩ := free x hit (was.live x safe.live)
      exact was.mine q mem x other safe, now.mine⟩ }

/-- A new range meets no range that was in use and did not meet the old
storage. -/
theorem Now.away (was : Now G S A sp depth w l n k m) (fresh : Fresh G m m' old r)
    (sub : Covered l' l) (other : ∀ o ∈ old, Away o l') : Away r l' :=
  fun s mem x hit both => by
    obtain ⟨q, at_, part⟩ := sub s mem
    obtain ⟨o, own, inner⟩ := (fresh x hit).2.2.2 ((was.held q at_ x (part x both)).live)
    exact other o own s mem x inner both

/-- A range that was not both writable and in use meets no range that the
function writes and relies on. -/
theorem Now.unseen (was : Now G S A sp depth w l n k m) (h : Unseen G m r)
    (sub_w : Covered l' w) (sub_l : Covered l' l) : Away r l' := fun s mem x hit both => by
  obtain ⟨q, at_, part⟩ := sub_w s mem
  obtain ⟨u, other, part'⟩ := sub_l s mem
  exact h x hit (was.able q at_ x (part x both)).1 (was.held u other x (part' x both)).live

/-- A call that reuses no storage. -/
theorem others_nil {l : List (Word × Nat)} : ∀ o ∈ ([] : List (Word × Nat)), Away o l :=
  fun _ mem => by cases mem

/-- One more range whose storage a call can reuse. -/
theorem others_cons {o : Word × Nat} (one : Away o l) (more : ∀ o ∈ old, Away o l) :
    ∀ u ∈ o :: old, Away u l := List.forall_mem_cons.mpr ⟨one, more⟩

/-- A range that nobody relies on joins the first list. -/
theorem Now.scratch (h : Now G S A sp depth w l n k m) (spot : Scratch G m r) :
    Now G S A sp depth (r :: w) l n k m := { h with
  able := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(spot x hit).1, (spot x hit).2.1,
    fun input => (spot x hit).2.2 (h.world.live x input)⟩, h.able⟩
  mine := List.forall_mem_cons.mpr ⟨fun x hit safe =>
    absurd (h.live x safe.live) (spot x hit).2.2, h.mine⟩ }

/-- It meets no range that calls leave alone. -/
theorem Now.scratch_away (h : Now G S A sp depth w l n k m) (spot : Scratch G m r) : Away r l :=
  fun s mem x hit other => (spot x hit).2.2 (h.held s mem x other).live

/-- A range that calls leave alone joins the second list. It may be one that
the function cannot write, such as a table of the runtime. -/
theorem Now.hold (h : Now G S A sp depth w l n k m) (held : Held G sp m r) :
    Now G S A sp depth w (r :: l) n k m :=
  { h with held := List.forall_mem_cons.mpr ⟨held, h.held⟩ }

/-- Calls leave the inputs alone. -/
theorem Now.input (h : Now G S A sp depth w l n k m) (own : Within S.I r) :
    Now G S A sp depth w (r :: l) n k m := h.hold fun x hit =>
  have own := own x hit
  ⟨h.world.live x own, h.world.plain x own, (h.world.off x own).imp_right h.stack.high.trans⟩

/-- The ranges that the function has allocated are new for its caller. -/
theorem Now.news (h : Now G S A sp depth w l n k m) (mem : r ∈ n) : Fresh G A.mem m [] r :=
  h.made r mem

end BtcLean.Impl.ISA.RV64.Go
