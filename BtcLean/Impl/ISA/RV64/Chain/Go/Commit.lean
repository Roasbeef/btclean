import BtcLean.Impl.ISA.RV64.Chain.Go.Pool

/-!
  # Writes to a pool

  A function may write its known ranges and the ranges of a pool in one stretch.

  Checked claims:
  * `Now.commit`: the state behind the writes.
  * `same_off`: a range that meets no written range keeps its bytes.
  * `same_all`: two stretches keep the bytes of some ranges.
  * `leads_then`: a run up to an address, and the rest of the run.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
  {w l new hs : List (Word × Nat)} {m m' heap : Memory} {pc at_ : Word} {r : Nat → Word}
  {out : (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- The state behind writes to the known ranges and the pool. -/
theorem Now.commit (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (stores : Changes (w ++ hs) m m') :
    Now G S A sp depth w l new k m' ∧ Pool G S A sp l hs m' :=
  have after := (now.with_pool pool).stores stores
  ⟨after.drop_pool, after.pool pool.away⟩

/-- A range that meets no written range keeps its bytes. -/
theorem same_off {s : Word × Nat} (stores : Changes w m m') (far : Away s w) : Same s m m' :=
  fun x hit => stores x (outside_iff.mpr fun q one other => far q one x hit other)

/-- Two stretches keep the bytes of these ranges. -/
theorem same_all (one : ∀ s ∈ hs, Same s m m') (two : ∀ s ∈ hs, Same s m' heap) :
    ∀ s ∈ hs, Same s m heap := fun s mem x hit => (two s mem x hit).trans (one s mem x hit)

/-- The run up to the address `at_`, and the rest of the run. -/
theorem leads_then (path : Leads G.p G.lib ⟨pc, r, m⟩ fun t => t.pc = at_ ∧ out t.regs t.mem)
    (next : ∀ q heap, out q heap → Frozen G.p m heap → Leads G.p G.lib ⟨at_, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m⟩ post := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, out⟩, frozen⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  exact next q heap out frozen

end BtcLean.Impl.ISA.RV64.Go
