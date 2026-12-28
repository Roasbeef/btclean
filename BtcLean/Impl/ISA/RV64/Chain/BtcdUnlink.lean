import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdStatusCall
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.ReorgRenew

/-!
  # Removing the first block of a reorganization on RV64

  The function getReorganizeNodes empties the list of the blocks to attach if one
  of their ancestors is invalid. It removes the element at the front first, and
  then changes the status of its block.

  Checked claims:
  * `leads_unlink`: the element at the front leaves the list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {i v D L f a x : Word} {e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

/-- The state behind the removal of the element at `x`. -/
abbrev Unlinked (G : Program) (S : Given) (A : Activation) (u : Nat → Word) (i v D L f : Word)
    (new : List (Word × Nat)) (e : Nat) (X : List (Word × Nat)) (x a : Word) (xs vs : List Word)
    (m : Memory) (t : State) : Prop :=
  t.pc = 0x2dee70#64 ∧ (∀ s ∈ X, Same s m t.mem) ∧ Same (D, 48) m t.mem ∧
    t.regs 5 = x ∧ t.regs 8 = xs.headD 0#64 ∧ readLE t.mem (x + 32#64) 8 = a ∧
      ReorgWalk G S A u i v D L f new e X L xs vs t.regs t.mem

set_option maxRecDepth 65536 in
/-- The links around the element at `x` change. -/
private theorem leads_relink (rt : Runtime G)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) r m)
    (at_ : r 5 = x) (list : r 11 = L) (second : r 6 = xs.headD L) (home' : r 7 = L)
    (rest : r 8 = xs.headD 0#64) :
    Leads G.p G.lib ⟨0x2deea2#64, r, m⟩ (Unlinked G S A u i v D L f new e X x a xs vs m) := by
  obtain ⟨now, pool⟩ := walk.take
  have top := walk.state.top
  have thread := walk.state.thread
  have slots := walk.state.slots
  have free' := slots.free'
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := id fr
  obtain ⟨first, prev, ring⟩ := walk.list.ring
  have next := ring.first
  have back := walk.list.last
  have still := now.world.still
  have some : x ≠ 0#64 := walk.list.some x (.head _)
  have mine : Owned G.p.readable G.p.writable 8 (x, 40) := walk.owned _ (.head _)
  have value : ElementAt m L x a := by cases walk.list.values with | cons one _ => exact one
  obtain ⟨home, type, node⟩ := value
  have flag := rt.flag
  have head : Owned G.p.readable G.p.writable 8 (xs.headD L, 40) := by
    cases xs with
    | nil => exact (by region : Owned G.p.readable G.p.writable 8 (L, 40))
    | cons y _ => exact walk.owned _ (.tail _ (.head _))
  have lone : Away (x, 40) (reorgHolds u i v D L) :=
    walk.pool.away (x, 40) (List.mem_append_right _ (.head _))
  delta reorgHolds reorgWrites at now pool lone
  go_run
  go_meet_keep pool 0x2deecc [5 ↦ x, 6 ↦ xs.headD L, 7 ↦ L, 8 ↦ xs.headD 0#64, 11 ↦ L]
    with q₁ heap
  have all := bytes
  go_run
  go_meet_keep pool 0x2def10 [5 ↦ x, 6 ↦ xs.headD L, 8 ↦ xs.headD 0#64, 9 ↦ L, 11 ↦ L]
    with q₂ heap
  replace all := same_all all bytes
  obtain ⟨rest, slot, -, off, apart, -⟩ := walk.list.pop
  have off₁ : Away (xs.headD L + 8#64, 8) [(L, 8), (L + 16#64, 32), (x, 40), (D, 48), (v, 4),
      (i + 24#64, 24), (i + 56#64, 8), (u 2 + 8#64, 16), (u 2 + 18446744073709551528#64, 88)] := by
    refine away_cons (off _ (by simp)) (away_cons (off _ (by simp)) ?_)
    repeat' first | exact away_nil | refine away_cons ?_ ?_
    all_goals exact link_apart slot (by region) fun s mem =>
      pool.away s (List.mem_append_right _ mem) _ (by simp)
  go_run 864
  have still := now.world.still
  refine leads_name (fun final => (readLE final L 8 = xs.headD L ∧
    readLE final (xs.headD L + 8#64) 8 = L ∧
    readLE final (L + 40#64) 8 = readLE m (L + 40#64) 8 - 1#64 ∧
    readLE final (x + 32#64) 8 = a ∧
    (xs ≠ [] → readLE final (L + 8#64) 8 = readLE m (L + 8#64) 8)) ∧
    ReorgSlots u i v D L f final ∧ Same (D, 48) m final ∧ Same (i + 56#64, 8) m final ∧
    Changes [(xs.headD L + 8#64, 8), (L, 48), (x, 40)] heap final) ⟨?_, ?_, ?_, ?_, ?_⟩
    fun final ⟨⟨one, two, count, value, last⟩, slots, empty, index, writes⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, fun some => ?_⟩
    on_goal 5 => have := apart some
    all_goals simp only [readMemory]
    rw [BitVec.sub_eq_add_neg]
    rfl
  · exact slots.same (by region) (by region) (by region) (slots.free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  have done := walk.pop now pool all writes index slots
    (q := Btcd.RiscV.put (Btcd.RiscV.put q₂ 10 btcdRV64NodePointerTypeBase) 6 0x55bd20#64)
    (by simp only [↓readPut]) (by simp only [↓readPut]) one two count last
  refine .done ⟨rfl, done.2, empty, ?_, ?_, value, done.1⟩
  all_goals simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- `Remove` takes the element at the front away. Register X8 has the element
behind it, or zero at the end of the list. -/
theorem leads_unlink (rt : Runtime G)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) r m)
    (at_ : r 5 = x) (list : r 11 = L) :
    Leads G.p G.lib ⟨0x2dee86#64, r, m⟩ (Unlinked G S A u i v D L f new e X x a xs vs m) := by
  obtain ⟨now, pool⟩ := walk.take
  have top := walk.state.top
  have thread := walk.state.thread
  have next := walk.list.ring.2.2.first
  have some : x ≠ 0#64 := walk.list.some x (.head _)
  have mine : Owned G.p.readable G.p.writable 8 (x, 40) := walk.owned _ (.head _)
  have value : ElementAt m L x a := by cases walk.list.values with | cons one _ => exact one
  obtain ⟨home, type, node⟩ := value
  go_run
  rw [ite_eq_right some]
  go_run
  rw [ite_eq_right fr.some.2]
  have moved (q : Nat → Word) (top : q 2 = r 2) (thread : q 27 = r 27) :
      ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) q m :=
    { walk with state := { walk.state with
      top := top.trans walk.state.top, thread := thread.trans walk.state.thread } }
  cases xs with
  | nil =>
    go_run
    rw [ite_eq_left List.headD_nil]
    go_run 914
    exact leads_relink rt code jumps fr (moved _ rfl rfl) at_ list rfl rfl rfl
  | cons y ys =>
    have far := walk.list.away (y, 40) (.tail _ (.head _))
    have other : y ≠ L := by
      rintro rfl
      exact far y (by simp [Hits]) (by simp [Hits])
    simp only [List.headD_cons]
    go_run
    rw [ite_eq_right other]
    go_run 914
    exact leads_relink rt code jumps fr (moved _ rfl rfl) at_ list rfl rfl rfl

end BtcLean.Impl.ISA.RV64.Chain
