import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # Objects that a Go function does not change for a while

  A function can change an object in one part of its run and only read it in
  another part. In the second part the object is an input like all others. This
  module turns a state of a run into one with more inputs, and back.

  Checked claims:
  * `Fresh.off`: new objects are not on the stack.
  * `World.keep`, `Ready.keep`, `Now.keep`: ranges in use that are not on the
    stack can become inputs.
  * `Now.thaw`: they can become ranges to write again.
  * `Now.onward`: a run of the second kind to the return is a run of the whole
    function.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The range is in use. It has no records, and it is not on the stack. -/
def Lasting (G : Program) (m : Memory) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → G.heap.live m x ∧ ¬G.heap.records x ∧
    (x.toNat < G.heap.floor ∨ G.top ≤ x.toNat)

/-- The range is not on the stack. -/
def Off (G : Program) (r : Word × Nat) : Prop :=
  ∀ x, Hits r x → x.toNat < G.heap.floor ∨ G.top ≤ x.toNat

variable {G : Program} {S S' : Given} {A : Activation} {sp pc base : Word} {depth k cost : Nat}
  {w l n w' l' K rs ws old : List (Word × Nat)} {m m₀ m' : Memory} {r : Nat → Word}
  {s : Word × Nat} {out out' : (Nat → Word) → Memory → Prop} {t : State}

/-- A part of a lasting range. -/
theorem Lasting.part (h : Lasting G m s) {q : Word × Nat} (part : Part q s) : Lasting G m q :=
  fun x hit => h x (part x hit)

/-- An input lasts. -/
theorem World.lasting (h : World G S m) (own : Within S.I s) : Lasting G m s := fun x hit =>
  ⟨h.live x (own x hit), h.plain x (own x hit), h.off x (own x hit)⟩

/-- A lasting range stays one while it is in use. -/
theorem Lasting.grown (h : Lasting G m s) (live : ∀ x, G.heap.live m x → G.heap.live m' x) :
    Lasting G m' s := fun x hit => ⟨live x (h x hit).1, (h x hit).2⟩

/-- A new object lasts, also when it reuses other lasting objects. -/
theorem Fresh.lasting (h : Fresh G m m' old s) (world : World G S m)
    (last : ∀ o ∈ old, Lasting G m o) : Lasting G m' s := fun x hit => by
  obtain ⟨_, plain, live, origin⟩ := h x hit
  refine ⟨live, plain, ?_⟩
  by_contra! both
  obtain ⟨o, mem, other⟩ := origin (world.stack x both.1 both.2)
  exact absurd (last o mem x other).2.2 (by omega)

/-- A range that calls leave alone lasts if it is not on the stack. -/
theorem Off.lasting (h : Off G s) (held : Held G sp m s) : Lasting G m s := fun x hit =>
  ⟨(held x hit).live, (held x hit).user, h x hit⟩

/-- A part of a range that is not on the stack. -/
theorem Off.part (h : Off G s) {q : Word × Nat} (part : Part q s) : Off G q :=
  fun x hit => h x (part x hit)

/-- A new object is not on the stack, also when it reuses other objects. -/
theorem Fresh.off (h : Fresh G m m' old s) (world : World G S m) (off : ∀ o ∈ old, Off G o) :
    Off G s := fun x hit => by
  by_contra! both
  obtain ⟨o, mem, other⟩ := (h x hit).2.2.2 (world.stack x both.1 both.2)
  exact absurd (off o mem x other) (by omega)

/-- Calls leave a lasting range alone. -/
theorem Lasting.held (h : Lasting G m s) (high : sp.toNat ≤ G.top) : Held G sp m s :=
  fun x hit => ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.imp_right high.trans⟩

/-- Lasting ranges become inputs. -/
theorem World.keep (h : World G S m) (last : ∀ s ∈ K, Lasting G m s) : World G (S.keep m K) m where
  still _ _ := rfl
  live x own := own.elim (h.live x) fun ⟨s, mem, hit⟩ => (last s mem x hit).1
  plain x own := own.elim (h.plain x) fun ⟨s, mem, hit⟩ => (last s mem x hit).2.1
  off x own := own.elim (h.off x) fun ⟨s, mem, hit⟩ => (last s mem x hit).2.2
  stack := h.stack
  guard := h.guard
  guard_in x hit := .inl (h.guard_in x hit)
  tidy := h.tidy

/-- The bound of the stack is the same. -/
theorem Stack.keep (h : Stack G S sp depth) (world : World G S m) :
    Stack G (S.keep m K) sp depth where
  low := h.low
  high := h.high
  aligned := h.aligned
  bound := by
    change (readLE m _ 8).toNat + _ ≤ _
    rw [read_agree fun x hit => world.still x (world.guard_in x hit)]
    exact h.bound

/-- A range that meets no new input can still be written. -/
theorem Able.keep (h : Able G S s) (away : Away s K) : Able G (S.keep m K) s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, fun own => own.elim (h x hit).2.2 fun ⟨q, mem, other⟩ =>
    away q mem x hit other⟩

/-- A function can start with more inputs. -/
theorem Ready.keep (h : Ready G S r m rs l depth cost) (last : ∀ s ∈ K, Lasting G m s)
    (away : ∀ s ∈ rs, Away s K) : Ready G (S.keep m K) r m rs l depth cost :=
  { h with
    world := h.world.keep last
    stack := h.stack.keep h.world
    able := fun s mem => (h.able s mem).keep (away s mem) }

/-- The rest of a run can have more inputs. It is a run of its own. -/
theorem Now.keep (h : Now G S A sp depth w l n k m) (last : ∀ s ∈ K, Lasting G m s)
    (sub : Covered w' w) (use : Covered l' l) (away : ∀ s ∈ w', Away s K) :
    Now G (S.keep m K) ⟨A.base, w', k, m⟩ sp depth w' l' [] k m where
  world := h.world.keep last
  first := h.world.keep last
  stack := h.stack.keep h.world
  under := h.under
  able s mem := by
    obtain ⟨q, at_, part⟩ := sub s mem
    exact ((h.able q at_).part part).keep (away s mem)
  held s mem := by obtain ⟨q, at_, part⟩ := use s mem; exact (h.held q at_).part part
  mine s mem x hit _ off := outside_iff.mp off s mem hit
  made _ mem := by cases mem
  live _ := id
  room := le_rfl
  enough := by
    have := h.room
    have := h.enough
    dsimp only
    omega
  kept _ _ _ := rfl

/-- Some inputs become ranges to write again. -/
theorem Now.thaw (h : Now G S' ⟨base, ws, cost, m₀⟩ sp depth w l n k m) (e : Extends S S')
    (first : World G S m₀) (able : ∀ s ∈ K, Able G S s) (own : ∀ s ∈ K, Within S'.I s)
    (sub : ∀ s ∈ ws, s ∈ rs) (more : ∀ s ∈ K, s ∈ rs) :
    Now G S ⟨base, rs, cost, m₀⟩ sp depth (w ++ K) (l ++ K) n k m where
  world := {
    still := fun x own => (h.world.still x (e.sub x own)).trans (e.same x own)
    live := fun x own => h.world.live x (e.sub x own)
    plain := fun x own => h.world.plain x (e.sub x own)
    off := fun x own => h.world.off x (e.sub x own)
    stack := h.world.stack
    guard := h.world.guard
    guard_in := first.guard_in
    tidy := h.world.tidy }
  first := first
  stack := { h.stack with
    bound := by
      rw [← e.read first.guard_in]
      exact h.stack.bound }
  under := h.under
  able s mem := (List.mem_append.mp mem).elim
    (fun mem x hit => ⟨(h.able s mem x hit).1, (h.able s mem x hit).2.1, fun own =>
      (h.able s mem x hit).2.2 (e.sub x own)⟩) (able s)
  held s mem := (List.mem_append.mp mem).elim (h.held s) fun mem =>
    (h.world.lasting (own s mem)).held h.stack.high
  mine s mem x hit safe off := (List.mem_append.mp mem).elim
    (fun mem => h.mine s mem x hit safe
      (outside_iff.mpr fun q one => outside_iff.mp off q (sub q one)))
    fun mem => outside_iff.mp off s (more s mem) hit
  made := h.made
  live := h.live
  room := h.room
  enough := h.enough
  kept x safe off := h.kept x safe (outside_iff.mpr fun q one => outside_iff.mp off q (sub q one))

/-- The rest of a run ends the whole run. -/
theorem Now.onward (h : Now G S ⟨r 2, rs, cost, m₀⟩ sp depth w l n k m) (sub : Covered w' w)
    (back : Returned G ⟨pc, r, m⟩ w' k out t) (result : out t.regs t.mem → out' t.regs t.mem) :
    Returned G ⟨pc, r, m₀⟩ rs cost out' t where
  at_ := back.at_
  top := back.top
  thread := back.thread
  live x use := back.live x (h.live x use)
  room := by
    have := h.room
    have := back.room
    dsimp only at *
    omega
  tidy := back.tidy
  kept x safe off := by
    refine (back.kept x ⟨h.live x safe.live, safe.user, safe.high⟩
      (outside_iff.mpr fun s mem hit => ?_)).trans (h.kept x safe off)
    obtain ⟨q, one, part⟩ := sub s mem
    exact h.mine q one x (part x hit) safe off
  out := result back.out

/-- What is new behind a later state is new behind an earlier one. -/
theorem Now.newer (h : Now G S A sp depth w l n k m) (fresh : Fresh G m m' old s) :
    Fresh G A.mem m' old s := fun x hit =>
  ⟨(fresh x hit).1, (fresh x hit).2.1, (fresh x hit).2.2.1, fun live =>
    (fresh x hit).2.2.2 (h.live x live)⟩

end BtcLean.Impl.ISA.RV64.Go
