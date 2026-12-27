import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdStatusCall
import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.ReorgRenew

/-!
  # Removing the first block of a reorganization on x86-64

  The function getReorganizeNodes empties the list of the blocks to attach if one
  of their ancestors is invalid. It removes the element at the front first, and
  then changes the status of its block.

  Checked claims:
  * `leads_unlink`: the element at the front leaves the list.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {i v D L f a x : Word} {e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

/-- The state behind the removal of the element at `x`. -/
abbrev Unlinked (G : Program) (S : Given) (A : Activation) (u : Nat → Word) (i v D L f : Word)
    (new : List (Word × Nat)) (e : Nat) (X : List (Word × Nat)) (x a : Word) (xs vs : List Word)
    (m : Memory) (fs : Word) (t : State) : Prop :=
  t.fsBase = fs ∧ t.pc = 0x7a49ee#64 ∧ (∀ s ∈ X, Same s m t.mem) ∧ Same (D, 48) m t.mem ∧
    t.regs 2 = x ∧ t.regs 0 = xs.headD 0#64 ∧ readLE t.mem (x + 32#64) 8 = a ∧
      ReorgWalk G S A u i v D L f new e X L xs vs t.regs t.mem

set_option maxRecDepth 65536 in
/-- The links around the element at `x` change. -/
private theorem leads_relink (rt : Runtime G)
    (code : Linked G.p BtcdBestAMD64.image m)
    (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) r m)
    (at_ : r 2 = x) (list : r 3 = L) (second : r 7 = xs.headD L) (home' : r 6 = L)
    (rest : r 0 = xs.headD 0#64) :
    Leads G.p G.lib ⟨0x7a4a41#64, r, g, m, fs⟩
      (Unlinked G S A u i v D L f new e X x a xs vs m fs) := by
  obtain ⟨now, pool⟩ := walk.take
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id walk.state.mid
  have slots := walk.state.slots
  have free' := slots.free'
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  obtain ⟨first, prev, ring⟩ := walk.list.ring
  have next := ring.first
  have back := walk.list.last
  have still := now.world.still
  have some : x ≠ 0#64 := walk.list.some x (.head _)
  have mine : Owned (reads G.p) (writes G.p) 8 (x, 40) := walk.owned _ (.head _)
  have value : ElementAt m L x a := by cases walk.list.values with | cons one _ => exact one
  obtain ⟨home, type, node⟩ := value
  have flag := rt.flag
  have head : Owned (reads G.p) (writes G.p) 8 (xs.headD L, 40) := by
    cases xs with
    | nil => exact (by region : Owned (reads G.p) (writes G.p) 8 (L, 40))
    | cons y _ => exact walk.owned _ (.tail _ (.head _))
  have lone : Away (x, 40) (reorgHolds u i v D L) :=
    walk.pool.away (x, 40) (List.mem_append_right _ (.head _))
  delta reorgHolds reorgWrites at now pool lone
  xgo_run
  xgo_meet_keep pool 0x7a4a65 [0 ↦ xs.headD 0#64, 2 ↦ x, 3 ↦ L, 6 ↦ L, 7 ↦ xs.headD L]
    with q₁ heap
  have all := bytes
  xgo_run
  xgo_meet_keep pool 0x7a4aa4 [0 ↦ xs.headD 0#64, 2 ↦ x, 3 ↦ L, 6 ↦ xs.headD L, 7 ↦ L]
    with q₂ heap
  replace all := same_all all bytes
  obtain ⟨rest, slot, -, off, apart, -⟩ := walk.list.pop
  have off₁ : Away (xs.headD L + 8#64, 8) [(L, 8), (L + 16#64, 32), (x, 40), (D, 48), (v, 4),
      (i + 24#64, 24), (i + 56#64, 8), (u 4, 8), (u 4 + 8#64, 16),
      (u 4 + 18446744073709551520#64, 96)] := by
    refine away_cons (off _ (by simp)) (away_cons (off _ (by simp)) ?_)
    repeat' first | exact away_nil | refine away_cons ?_ ?_
    all_goals exact link_apart slot (by region) fun s mem =>
      pool.away s (List.mem_append_right _ mem) _ (by simp)
  xgo_run 942
  have still := now.world.still
  refine leads_name (fun final => (readLE final L 8 = xs.headD L ∧
    readLE final (xs.headD L + 8#64) 8 = L ∧
    readLE final (L + 40#64) 8 = readLE m (L + 40#64) 8 - 1#64 ∧
    readLE final (x + 32#64) 8 = a ∧
    (xs ≠ [] → readLE final (L + 8#64) 8 = readLE m (L + 8#64) 8)) ∧
    ReorgSlots u i v D L f final ∧ Same (D, 48) m final ∧ Same (i + 56#64, 8) m final ∧
    Changes [(xs.headD L + 8#64, 8), (L, 48), (x, 40)] heap final) ⟨?_, ?_, ?_, ?_, ?_⟩
    fun final ⟨⟨one, two, count, value, last⟩, slots, empty, index, wrote⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, fun some => ?_⟩
    on_goal 5 => have := apart some
    all_goals simp only [readMemory]
    rw [BitVec.sub_eq_add_neg]
    rfl
  · exact slots.same (by region) (by region) (slots.free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  have done := fun q mid => walk.pop (q := q) now pool all wrote index slots mid one two count last
  refine .done ⟨rfl, rfl, (done q₂ (by xgo_midway)).2, empty, ?_, ?_, value, (done _ ?_).1⟩
  · simp only [↓readPut]
  · simp only [↓readPut]
  · xgo_midway

set_option maxRecDepth 65536 in
/-- `Remove` takes the element at the front away. Register RAX has the element
behind it, or zero at the end of the list. -/
theorem leads_unlink (rt : Runtime G)
    (code : Linked G.p BtcdBestAMD64.image m)
    (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) r m)
    (at_ : r 2 = x) (list : r 3 = L) :
    Leads G.p G.lib ⟨0x7a4a20#64, r, g, m, fs⟩
      (Unlinked G S A u i v D L f new e X x a xs vs m fs) := by
  obtain ⟨now, pool⟩ := walk.take
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id walk.state.mid
  have next := walk.list.ring.2.2.first
  have some : x ≠ 0#64 := walk.list.some x (.head _)
  have mine : Owned (reads G.p) (writes G.p) 8 (x, 40) := walk.owned _ (.head _)
  have value : ElementAt m L x a := by cases walk.list.values with | cons one _ => exact one
  obtain ⟨home, type, node⟩ := value
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  rw [ite_eq_right fr.some.2]
  have moved (q : Nat → Word) (mid : Midway G 88 u A.mem q m) :
      ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) q m :=
    { walk with state := { walk.state with mid := mid } }
  cases xs with
  | nil =>
    xgo_run
    rw [ite_eq_left List.headD_nil.symm]
    xgo_run 1025
    exact leads_relink rt code fr (moved _ (by xgo_midway)) at_ list rfl rfl rfl
  | cons y ys =>
    have far := walk.list.away (y, 40) (.tail _ (.head _))
    have other : y ≠ L := by
      rintro rfl
      exact far y (by simp [Hits]) (by simp [Hits])
    simp only [List.headD_cons]
    xgo_run
    rw [ite_eq_right other.symm]
    xgo_run 1025
    exact leads_relink rt code fr (moved _ (by xgo_midway)) at_ list rfl rfl rfl

end BtcLean.Impl.ISA.X86.Chain
