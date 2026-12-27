import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.X86.Chain.Go.Inputs
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The end of a part of a run with more inputs on x86-64

  A function can use its own ranges as inputs for a while. After this part it
  may write them again.

  Checked claims:
  * `now_resume`: the state behind such a part is a state of the whole run.
  * `Returned.still`: a function has not changed its inputs.
  * `Returned.wider`: a function may write more ranges and cost more.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Able Extends Given Now World)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S S' : Given} {sp pc fs : Word} {depth d k cost : Nat} {g : Flags}
  {ws rs l hs : List (Word × Nat)} {m m₀ : Memory} {r : Nat → Word} {f : Word × Nat}
  {out out' : (Nat → Word) → Memory → Prop} {t : State}

/-- A state of a part with more inputs is a state of the whole run. The function
may write all its ranges again. -/
theorem now_resume
    (now : Now G.base S' ⟨r 4, ws, cost, m₀⟩ sp depth (f :: ws) (f :: (r 4, 8) :: ws) [] k m)
    (ready : Ready G S r m₀ rs l d cost) (e : Extends S S') (sub : Covered ws rs) :
    Now G.base S ⟨r 4, rs ++ hs, cost, m₀⟩ sp depth (f :: rs) (f :: (r 4, 8) :: rs) [] k m := by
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
    held := List.forall_mem_cons.mpr ⟨now.held f (.head _), List.forall_mem_cons.mpr
      ⟨now.held _ (.tail _ (.head _)), fun s mem =>
        ((ready.held s mem).deeper now.under).grown now.live⟩⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe off =>
      now.mine f (.head _) x hit safe (less off), fun s mem x hit _ off =>
        outside_iff.mp off s (List.mem_append_left _ mem) hit⟩
    made := now.made
    live := now.live
    room := now.room
    enough := now.enough
    kept := fun x safe off => now.kept x safe (less off) }

/-- A function has not changed the inputs that it relied on. -/
theorem Returned.still (back : Returned G ⟨pc, r, g, m, fs⟩ rs cost out t)
    (world : World G.base S m) (high : (r 4).toNat ≤ G.top) (able : ∀ s ∈ rs, Able G.base S s) :
    Still S.I m t.mem := fun x own =>
  back.kept x ⟨world.live x own, world.plain x own, (world.off x own).imp_right high.trans⟩
    (outside_iff.mpr fun s mem hit => (able s mem x hit).2.2 own)

/-- A function that writes fewer ranges at a smaller cost is a function that may
write more ranges. -/
theorem Returned.wider (back : Returned G ⟨pc, r, g, m, fs⟩ ws k out t) (sub : Covered ws rs)
    (cheap : k ≤ cost) (next : out t.regs t.mem → out' t.regs t.mem) :
    Returned G ⟨pc, r, g, m, fs⟩ rs cost out' t :=
  { back with
    room := back.room.trans (Nat.add_le_add_left cheap _)
    kept := fun x safe off => back.kept x safe (outside_iff.mpr fun q mem hit => by
      obtain ⟨t, one, part⟩ := sub q mem
      exact outside_iff.mp off t one (part x hit))
    out := next back.out }

end BtcLean.Impl.ISA.X86.Go
