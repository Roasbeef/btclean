import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.ListSlot
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.ReorgWalk

/-!
  # A changed list in btcd's getReorganizeNodes on x86-64

  Checked claims:
  * `ReorgWalk.renew`: the state of a loop behind a change of its list.
  * `ReorgWalk.keep`: the state behind other writes.
  * `ReorgWalk.front`: the state behind `PushFront`.
  * `ReorgWalk.take` and `ReorgWalk.pop`: the state before and behind `Remove`.
  * `link_apart` and `link_same`: the link that changes meets no other range.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Fresh Given Now Pool elements same_off)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r q : Nat → Word} {m heap final : Memory}
  {i v D L f a l y : Word} {e c : Nat} {new X more w : List (Word × Nat)} {xs vs ys us : List Word}

/-- The function has written the known ranges, the new ranges `more` and the
pool. The list may have elements from `more`. -/
theorem ReorgWalk.renew
    (now : Now G.base S A (u 4 + 18446744073709551520#64) (G.deep + 104)
      (more ++ reorgWrites u i v D L)
      (more ++ reorgHolds u i v D L) new e heap)
    (pool : Pool G.base S A (u 4 + 18446744073709551520#64) (more ++ reorgHolds u i v D L)
      (X ++ elements xs) heap)
    (wrote : Changes w heap final)
    (sub : Covered w ((more ++ reorgWrites u i v D L) ++ (X ++ elements xs)))
    (set : Same (i + 56#64, 8) A.mem final) (slots : ReorgSlots u i v D L f final)
    (mid : Midway G 88 u A.mem q final)
    (list : ListAt final l ys us)
    (part : ∀ s ∈ elements ys, s ∈ more ++ elements xs) (far : ∀ s ∈ more ++ elements xs, Away s X)
    (owned : ∀ s ∈ more ++ elements xs, Owned (reads G.p) (writes G.p) 8 s)
    (fresh : ∀ s ∈ more ++ elements xs, Fresh G.base A.mem heap [] s)
    (apart : ∀ s ∈ more, Away s (reorgHolds u i v D L)) :
    ReorgWalk G S A u i v D L f new e X l ys us q final := by
  obtain ⟨now, pool⟩ := now.commit pool (wrote.parts sub)
  have here (s : Word × Nat) (mem : s ∈ more ++ elements xs) :
      Pool G.base S A (u 4 + 18446744073709551520#64) (reorgHolds u i v D L) [s] final := by
    rcases List.mem_append.mp mem with mem | mem
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> refine List.forall_mem_singleton.mpr ?_
      · exact now.able s (List.mem_append_left _ mem)
      · exact now.held s (List.mem_append_left _ mem)
      · exact now.mine s (List.mem_append_left _ mem)
      · exact apart s mem
    · refine (pool.sub fun t one => ?_).less fun t one => ⟨t, List.mem_append_right _ one, .refl⟩
      obtain rfl := List.mem_singleton.mp one
      exact List.mem_append_right _ mem
  have rest := (pool.sub fun t one => List.mem_append_left (elements xs) one).less
    (qs := reorgHolds u i v D L) fun t one => ⟨t, List.mem_append_right _ one, .refl⟩
  refine ⟨⟨now.less (fun t one => ⟨t, List.mem_append_right _ one, .refl⟩)
    (fun t one => ⟨t, List.mem_append_right _ one, .refl⟩) (fun t one => ⟨t, one, .refl⟩) le_rfl
    le_rfl, mid, set, slots⟩, rest.join ⟨?_, ?_, ?_, ?_⟩, list, ?_, ?_, ?_⟩
  · exact fun s mem => (here s (part s mem)).able s (.head _)
  · exact fun s mem => (here s (part s mem)).held s (.head _)
  · exact fun s mem => (here s (part s mem)).mine s (.head _)
  · exact fun s mem => (here s (part s mem)).away s (.head _)
  · exact fun s mem => far s (part s mem)
  · exact fun s mem => owned s (part s mem)
  · exact fun s mem => (fresh s (part s mem)).last ((here s (part s mem)).held s (.head _))

/-- The function has not changed the list. -/
theorem ReorgWalk.keep (walk : ReorgWalk G S A u i v D L f new c X l xs vs r m)
    (now : Now G.base S A (u 4 + 18446744073709551520#64) (G.deep + 104) (reorgWrites u i v D L)
      (reorgHolds u i v D L) new e heap)
    (pool : Pool G.base S A (u 4 + 18446744073709551520#64) (reorgHolds u i v D L)
      (X ++ elements xs) heap)
    (all : ∀ s ∈ X ++ elements xs, Same s m heap) (object : Same (l, 48) m heap)
    (index : Same (i + 56#64, 8) m heap) (slots : ReorgSlots u i v D L f heap)
    (mid : Midway G 88 u A.mem q heap) :
    ReorgWalk G S A u i v D L f new e X l xs vs q heap where
  state := ⟨now, mid, fun x hit => (index x hit).trans (walk.state.set x hit), slots⟩
  pool := pool
  list := walk.list.same object fun s mem => all s (List.mem_append_right _ mem)
  far := walk.far
  owned := walk.owned
  fresh s mem := (walk.fresh s mem).last (pool.held s (List.mem_append_right _ mem))

/-- The rest may cost less. -/
theorem ReorgWalk.cheaper (walk : ReorgWalk G S A u i v D L f new c X l xs vs r m) (le : e ≤ c) :
    ReorgWalk G S A u i v D L f new e X l xs vs r m :=
  have now := walk.state.now.less (fun t mem => ⟨t, mem, .refl⟩) (fun t mem => ⟨t, mem, .refl⟩)
    (fun t mem => ⟨t, mem, .refl⟩) le_rfl le
  { walk with state := { walk.state with now := now } }

/-- A link of the list or of an element avoids what they all avoid. -/
theorem link_apart {s t : Word × Nat} (slot : Covered [s] ((l, 48) :: elements xs))
    (one : Apart (l, 48) t) (two : ∀ q ∈ elements xs, Apart q t) : Apart s t := by
  obtain ⟨q, mem, part⟩ := slot _ (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact one.mono part
  · exact (two q mem).mono part

/-- It stays as long as they all do. -/
theorem link_same {s : Word × Nat} (slot : Covered [s] ((l, 48) :: elements xs))
    (one : Same (l, 48) m heap) (two : ∀ q ∈ elements xs, Same q m heap) : Same s m heap := by
  obtain ⟨q, mem, part⟩ := slot _ (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact fun x hit => one x (part x hit)
  · exact fun x hit => two q mem x (part x hit)

/-- The state behind `PushFront`. The new element is at `y`. -/
theorem ReorgWalk.front (walk : ReorgWalk G S A u i v D L f new c X L xs vs r m)
    (now : Now G.base S A (u 4 + 18446744073709551520#64) (G.deep + 104)
      ((y, 40) :: reorgWrites u i v D L) ((y, 40) :: reorgHolds u i v D L) new e heap)
    (pool : Pool G.base S A (u 4 + 18446744073709551520#64) ((y, 40) :: reorgHolds u i v D L)
      (X ++ elements xs) heap)
    (all : ∀ s ∈ X ++ elements xs, Same s m heap) (apart : Away (y, 40) (reorgHolds u i v D L))
    (made : Fresh G.base A.mem heap [] (y, 40)) (mine : Owned (reads G.p) (writes G.p) 8 (y, 40))
    (wrote : Changes [(xs.headD L + 8#64, 8), (L, 48), (y, 40)] heap final)
    (index : Same (i + 56#64, 8) m final) (slots : ReorgSlots u i v D L f final)
    (mid : Midway G 88 u A.mem q final)
    (one : readLE final L 8 = y)
    (two : readLE final (xs.headD L + 8#64) 8 = y)
    (count : readLE final (L + 40#64) 8 = readLE m (L + 40#64) 8 + 1#64)
    (next : readLE final y 8 = xs.headD L) (prev : readLE final (y + 8#64) 8 = L)
    (value : ElementAt final L y a)
    (last : xs ≠ [] → readLE final (L + 8#64) 8 = readLE m (L + 8#64) 8) :
    ReorgWalk G S A u i v D L f new e X L (y :: xs) (a :: vs) q final ∧
      ∀ s ∈ X, Same s m final := by
  have near (s : Word × Nat) (mem : s ∈ X ++ elements xs) : Apart s (y, 40) :=
    pool.away s mem _ (.head _)
  have clear (s : Word × Nat) (mem : s ∈ X ++ elements xs) : Apart s (L, 48) :=
    pool.away s mem _ (by simp)
  have some : y ≠ 0#64 := made.ne_zero (by decide)
  obtain ⟨rest, slot, parts, off, -, grown⟩ := walk.list.front (x := y)
    (away_cons (apart _ (by simp)) fun s mem => (near s (List.mem_append_right _ mem)).symm) some
  have old : ∀ s ∈ X, Same s m final := fun s mem x hit => by
    have mem' := List.mem_append_left (elements xs) mem
    refine (same_off wrote ?_ x hit).trans (all s mem' x hit)
    exact away_cons (link_apart slot (clear s mem').symm fun q one => walk.far q one s mem).symm
      (away_cons (clear s mem') (away_cons (near s mem') away_nil))
  refine ⟨ReorgWalk.renew (more := [(y, 40)]) now pool wrote ?_
    (fun x hit => (index x hit).trans (walk.state.set x hit)) slots mid
    (grown final a (fun t mem x hit => ?_) one two count next prev value last)
    (fun s mem => mem) ?_ ?_ ?_ ?_, old⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨⟨_, by simp, .refl⟩, List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩⟩
    obtain ⟨q, mem, part⟩ := slot _ (.head _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp, part⟩
    · exact ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), part⟩
  · obtain ⟨q, one, part⟩ := parts t mem
    have mem' := List.mem_append_right X one
    refine (same_off wrote ?_ x hit).trans (all q mem' x (part x hit))
    exact away_cons (off t (.tail _ (.tail _ mem))).symm (away_cons ((clear q mem').mono part)
      (away_cons ((near q mem').mono part) away_nil))
  · exact List.forall_mem_cons.mpr
      ⟨fun s mem => (near s (List.mem_append_left _ mem)).symm, walk.far⟩
  · exact List.forall_mem_cons.mpr ⟨mine, walk.owned⟩
  · exact List.forall_mem_cons.mpr ⟨made, fun s mem => (walk.fresh s mem).last
      (pool.held s (List.mem_append_right _ mem))⟩
  · exact List.forall_mem_singleton.mpr apart

/-- The element at the front joins the known ranges. -/
theorem ReorgWalk.take (walk : ReorgWalk G S A u i v D L f new e X l (y :: xs) vs r m) :
    Now G.base S A (u 4 + 18446744073709551520#64) (G.deep + 104)
        ((y, 40) :: reorgWrites u i v D L) ((y, 40) :: reorgHolds u i v D L) new e m ∧
      Pool G.base S A (u 4 + 18446744073709551520#64) ((y, 40) :: reorgHolds u i v D L)
        (X ++ elements xs) m := by
  have own (s : Word × Nat) (mem : s ∈ elements (y :: xs)) := List.mem_append_right X mem
  have front : (y, 40) ∈ elements (y :: xs) := .head _
  have away := (List.pairwise_cons.mp walk.list.apart).1
  have one : Pool G.base S A (u 4 + 18446744073709551520#64) (reorgHolds u i v D L) [(y, 40)] m :=
    walk.pool.sub (List.forall_mem_singleton.mpr (own _ front))
  have swap (l : List (Word × Nat)) : Covered ((y, 40) :: l) (l ++ [(y, 40)]) :=
    List.forall_mem_cons.mpr ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩,
      fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩⟩
  refine ⟨(walk.state.now.take one).less (swap _) (swap _) (fun s mem => ⟨s, mem, .refl⟩) le_rfl
    le_rfl, ?_⟩
  have rest := walk.pool.sub (ks := X ++ elements xs) fun s mem =>
    (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem => own s (.tail _ mem)
  refine { rest with away := fun s mem => away_cons ?_ (rest.away s mem) }
  rcases List.mem_append.mp mem with mem | mem
  · exact (walk.far _ front s mem).symm
  · exact (away s mem).symm

/-- The state behind `Remove` for the element at the front, which is at `y`. -/
theorem ReorgWalk.pop (walk : ReorgWalk G S A u i v D L f new c X L (y :: xs) (a :: vs) r m)
    (now : Now G.base S A (u 4 + 18446744073709551520#64) (G.deep + 104)
      ((y, 40) :: reorgWrites u i v D L) ((y, 40) :: reorgHolds u i v D L) new e heap)
    (pool : Pool G.base S A (u 4 + 18446744073709551520#64) ((y, 40) :: reorgHolds u i v D L)
      (X ++ elements xs) heap)
    (all : ∀ s ∈ X ++ elements xs, Same s m heap)
    (wrote : Changes [(xs.headD L + 8#64, 8), (L, 48), (y, 40)] heap final)
    (index : Same (i + 56#64, 8) m final) (slots : ReorgSlots u i v D L f final)
    (mid : Midway G 88 u A.mem q final)
    (one : readLE final L 8 = xs.headD L)
    (two : readLE final (xs.headD L + 8#64) 8 = L)
    (count : readLE final (L + 40#64) 8 = readLE m (L + 40#64) 8 - 1#64)
    (last : xs ≠ [] → readLE final (L + 8#64) 8 = readLE m (L + 8#64) 8) :
    ReorgWalk G S A u i v D L f new e X L xs vs q final ∧ ∀ s ∈ X, Same s m final := by
  have near (s : Word × Nat) (mem : s ∈ X ++ elements xs) : Apart s (y, 40) :=
    pool.away s mem _ (.head _)
  have clear (s : Word × Nat) (mem : s ∈ X ++ elements xs) : Apart s (L, 48) :=
    pool.away s mem _ (by simp)
  obtain ⟨rest, slot, parts, off, -, grown⟩ := walk.list.pop
  have front : (y, 40) ∈ elements (y :: xs) := .head _
  have more (s : Word × Nat) (mem : s ∈ elements xs) : s ∈ elements (y :: xs) := .tail _ mem
  have old : ∀ s ∈ X, Same s m final := fun s mem x hit => by
    have mem' := List.mem_append_left (elements xs) mem
    refine (same_off wrote ?_ x hit).trans (all s mem' x hit)
    have link := link_apart slot (clear s mem').symm fun q one => walk.far q (more q one) s mem
    exact away_cons link.symm (away_cons (clear s mem') (away_cons (near s mem') away_nil))
  refine ⟨ReorgWalk.renew (more := [(y, 40)]) now pool wrote ?_
    (fun x hit => (index x hit).trans (walk.state.set x hit)) slots mid
    (grown final (fun t mem x hit => ?_) one two count last)
    (fun s mem => more s mem) walk.far walk.owned ?_ ?_, old⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨⟨_, by simp, .refl⟩, List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩⟩
    obtain ⟨q, mem, part⟩ := slot _ (.head _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp, part⟩
    · exact ⟨q, List.mem_append_right _ (List.mem_append_right _ mem), part⟩
  · obtain ⟨q, one, part⟩ := parts t mem
    have mem' := List.mem_append_right X one
    refine (same_off wrote ?_ x hit).trans (all q mem' x (part x hit))
    exact away_cons (off t (.tail _ (.tail _ mem))).symm (away_cons ((clear q mem').mono part)
      (away_cons ((near q mem').mono part) away_nil))
  · exact List.forall_mem_cons.mpr ⟨(walk.fresh _ front).last (now.held _ (.head _)),
      fun s mem => (walk.fresh s (more s mem)).last
        (pool.held s (List.mem_append_right _ mem))⟩
  · exact List.forall_mem_singleton.mpr (walk.pool.away _ (List.mem_append_right _ front))

end BtcLean.Impl.ISA.X86.Chain
