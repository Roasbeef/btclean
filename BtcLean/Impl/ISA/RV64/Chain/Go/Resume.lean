import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Go.Narrow
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun

/-!
  # The end of a part of a run with more inputs

  A function can use its own ranges as inputs for a while. After this part it
  may write them again.

  Checked claims:
  * `Now.resume`: the state behind such a part is a state of the whole run.
  * `Returned.still`: a function has not changed its inputs.
  * `Returned.wider`: a function may write more ranges and cost more.
  * `Pool.later`: a pool stays one while its bytes are in use.
  * `Fresh.able`: a function may write what is new or reuses its storage.
  * `Fresh.apart`: such an object meets no object that the storage does not meet.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S S' : Given} {A : Activation} {sp : Word} {depth d k cost : Nat}
  {ws rs l hs old N : List (Word × Nat)} {m m₀ m' : Memory} {r : Nat → Word} {f s : Word × Nat}

/-- A state of a part with more inputs is a state of the whole run. The function
may write all its ranges again. -/
theorem Now.resume (now : Now G S' ⟨r 2, ws, cost, m₀⟩ sp depth (f :: ws) (f :: ws) [] k m)
    (ready : Ready G S r m₀ rs l d cost) (e : Extends S S') (sub : Covered ws rs) :
    Now G S ⟨r 2, rs ++ hs, cost, m₀⟩ sp depth (f :: rs) (f :: rs) [] k m := by
  have less {x : Word} (off : Outside (rs ++ hs) x) : Outside ws x :=
    outside_iff.mpr fun q mem hit => by
      obtain ⟨t, one, part⟩ := sub q mem
      exact outside_iff.mp off t (List.mem_append_left _ one) (part x hit)
  exact {
    world := now.world.fewer e ready.world.guard_in
    first := ready.world
    stack := { now.stack with
      bound := by
        rw [← e.read ready.world.guard_in]
        exact now.stack.bound }
    under := now.under
    able := List.forall_mem_cons.mpr ⟨fun x hit => ⟨(now.able f (.head _) x hit).1,
      (now.able f (.head _) x hit).2.1, fun own =>
        (now.able f (.head _) x hit).2.2 (e.sub x own)⟩, ready.able⟩
    held := List.forall_mem_cons.mpr ⟨now.held f (.head _), fun s mem =>
      ((ready.held s mem).deeper now.under).grown now.live⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe off =>
      now.mine f (.head _) x hit safe (less off), fun s mem x hit _ off =>
        outside_iff.mp off s (List.mem_append_left _ mem) hit⟩
    made := now.made
    live := now.live
    room := now.room
    enough := now.enough
    kept := fun x safe off => now.kept x safe (less off) }

/-- A function has not changed the inputs that it relied on. -/
theorem Returned.still {pc : Word} {out : (Nat → Word) → Memory → Prop} {t : Btcd.RiscV.State}
    (back : Returned G ⟨pc, r, m⟩ rs cost out t) (world : World G S m) (high : (r 2).toNat ≤ G.top)
    (able : ∀ s ∈ rs, Able G S s) : Still S.I m t.mem := fun x own =>
  back.kept x ⟨world.live x own, world.plain x own, (world.off x own).imp_right high.trans⟩
    (outside_iff.mpr fun s mem hit => (able s mem x hit).2.2 own)

/-- A function that writes fewer ranges at a smaller cost is a function that may
write more ranges. -/
theorem Returned.wider {pc : Word} {out out' : (Nat → Word) → Memory → Prop} {t : Btcd.RiscV.State}
    (back : Returned G ⟨pc, r, m⟩ ws k out t) (sub : Covered ws rs) (cheap : k ≤ cost)
    (next : out t.regs t.mem → out' t.regs t.mem) : Returned G ⟨pc, r, m⟩ rs cost out' t :=
  { back with
    room := back.room.trans (Nat.add_le_add_left cheap _)
    kept := fun x safe off => back.kept x safe (outside_iff.mpr fun q mem hit => by
      obtain ⟨t, one, part⟩ := sub q mem
      exact outside_iff.mp off t one (part x hit))
    out := next back.out }

/-- A pool stays one while its bytes are in use. -/
theorem Pool.later (h : Pool G S A sp l hs m) (live : ∀ x, G.heap.live m x → G.heap.live m' x) :
    Pool G S A sp l hs m' where
  able := h.able
  held s mem := (h.held s mem).grown live
  mine := h.mine
  away := h.away

/-- A function may write a new object, also when it reuses storage that the
function may write. -/
theorem Fresh.able (h : Fresh G m m' old s) (world : World G S m) (able : ∀ o ∈ old, Able G S o) :
    Able G S s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, fun own => by
    obtain ⟨o, mem, other⟩ := (h x hit).2.2.2 (world.live x own)
    exact (able o mem x other).2.2 own⟩

/-- It meets no other object in use that its storage does not meet. -/
theorem Fresh.apart (h : Fresh G m m' old s) (live : ∀ t ∈ N, ∀ x, Hits t x → G.heap.live m x)
    (away : ∀ o ∈ old, Away o N) : Away s N := fun t mem x hit other => by
  obtain ⟨o, one, two⟩ := (h x hit).2.2.2 (live t mem x other)
  exact away o one t mem x two other

end BtcLean.Impl.ISA.RV64.Go
