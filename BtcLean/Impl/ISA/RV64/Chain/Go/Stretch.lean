import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # A stretch of a function that writes few ranges

  A log line takes many instructions, but it changes only a small part of the
  frame. Its proof can forget the other ranges, much like the proof of a callee.

  Checked claims:
  * `Now.inner`: a stretch is a run of its own.
  * `Now.reached`: the end of this run.
  * `Now.behind`: the function goes on behind the stretch.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The run has reached the address `at_` with the stack pointer `sp`. It started
with the memory `m` and has written only the ranges `rs`. -/
abbrev Reached (G : Program) (at_ sp : Word) (m : Memory) (rs : List (Word × Nat)) (cost : Nat)
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  Returned G ⟨at_, fun k => if k = 1 then at_ else if k = 2 then sp else G.thread, m⟩ rs cost out t

variable {G : Program} {S : Given} {A : Activation} {sp at_ : Word} {depth k cost : Nat}
  {w l n w' l' rs hs : List (Word × Nat)} {m m₀ m' : Memory} {q : Nat → Word}
  {out : (Nat → Word) → Memory → Prop} {t : State}

/-- The stretch writes the ranges `w'` and may rely on the ranges `l'`. -/
theorem Now.inner (now : Now G S A sp depth w l n k m) (sub : Covered w' w) (use : Covered l' l)
    (cheap : cost ≤ k) : Now G S ⟨sp, w', cost, m⟩ sp depth w' l' [] cost m where
  world := now.world
  first := now.world
  stack := now.stack
  under := le_rfl
  able s mem := by obtain ⟨q, one, part⟩ := sub s mem; exact (now.able q one).part part
  held s mem := by obtain ⟨q, one, part⟩ := use s mem; exact (now.held q one).part part
  mine s mem x hit _ off := outside_iff.mp off s mem hit
  made _ mem := by cases mem
  live _ := id
  room := le_rfl
  enough := by
    have := now.room
    have := now.enough
    dsimp only
    omega
  kept _ _ _ := rfl

/-- The end of the stretch. -/
theorem Now.reached (now : Now G S ⟨sp, rs, cost, m₀⟩ sp depth w l n k m)
    (stores : Changes w m m') (top : q 2 = sp) (thread : q 27 = G.thread) (ok : out q m') :
    Leads G.p G.lib ⟨at_, q, m'⟩ (Reached G at_ sp m₀ rs cost out) := by
  have h := now.stores stores
  refine .done ⟨rfl, top, thread, h.live, ?_, h.world.tidy, h.kept, ok⟩
  have := h.room
  dsimp only at this ⊢
  omega

/-- The function behind the stretch. -/
theorem Now.behind (now : Now G S A sp depth w l n k m) (pool : Pool G S A sp l hs m)
    (back : Reached G at_ sp m rs cost out t) (sub : Covered rs w) (use : Covered rs l)
    (cheap : cost ≤ k) :
    Now G S A sp depth w l n (k - cost) t.mem ∧ Pool G S A sp l hs t.mem ∧ Spares l rs m t.mem ∧
      (∀ s ∈ hs, Same s m t.mem) ∧ Still S.I S.start t.mem := by
  have kept : ∀ x, G.heap.Safe sp m x → Outside rs x → t.mem x = m x := back.kept
  have able s (mem : s ∈ rs) : Able G S s := by
    obtain ⟨q, one, part⟩ := sub s mem
    exact (now.able q one).part part
  have still : Still S.I S.start t.mem := fun x own =>
    (kept x ⟨now.world.live x own, now.world.plain x own,
      (now.world.off x own).imp_right now.stack.high.trans⟩
      (outside_iff.mpr fun s mem hit => (able s mem x hit).2.2 own)).trans (now.world.still x own)
  refine ⟨?_, { pool with held := fun s mem => (pool.held s mem).grown back.live },
    fun s mem x hit off => kept x (now.held s mem x hit) off, fun s mem x hit => ?_, still⟩
  · exact {
      world := { now.world with
        still := still
        live := fun x own => back.live x (now.world.live x own)
        stack := fun x low high => back.live x (now.world.stack x low high)
        tidy := back.tidy }
      first := now.first
      stack := now.stack
      under := now.under
      able := now.able
      held := fun s mem => (now.held s mem).grown back.live
      mine := now.mine
      made := fun s mem x hit => by
        obtain ⟨one, two, three, four⟩ := now.made s mem x hit
        exact ⟨one, two, back.live x three, four⟩
      live := fun x use => back.live x (now.live x use)
      room := by
        have := now.room
        have := back.room
        dsimp only at *
        omega
      enough := now.enough
      kept := fun x safe off => by
        refine (kept x ⟨now.live x safe.live, safe.user, safe.high.imp_right now.under.trans⟩
          (outside_iff.mpr fun s mem hit => ?_)).trans (now.kept x safe off)
        obtain ⟨q, one, part⟩ := sub s mem
        exact now.mine q one x (part x hit) safe off }
  · refine kept x (pool.held s mem x hit) (outside_iff.mpr fun q one other => ?_)
    obtain ⟨u, two, part⟩ := use q one
    exact pool.away s mem u two x hit (part x other)

end BtcLean.Impl.ISA.RV64.Go
