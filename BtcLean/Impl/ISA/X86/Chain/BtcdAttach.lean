import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath
import BtcLean.Impl.ISA.X86.Chain.BtcdStatusCall
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.CleanByte
import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.ListSlot
import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.ReorgRenew

/-!
  # The blocks that a reorganization attaches on x86-64

  The function getReorganizeNodes walks from the new block down to the fork. It
  puts each node at the front of a list. It stops at a node that is known to be
  invalid.

  Checked claims:
  * `leads_attach`: the list has the nodes in the order of their heights.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Constant Fresh Given back back_next elements same_all)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {i v D L f a : Word} {n k e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- `PushFront` adds the node at `a` to the list at `L`. -/
theorem leads_pushFront (rt : Runtime G)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + G.fee) X L xs vs r m)
    (now_ : readLE m (u 4 + 18446744073709551568#64) 8 = a) :
    Leads G.p G.lib ⟨0x7a7793#64, r, g, m, fs⟩ fun t => t.pc = 0x7a7756#64 ∧ t.fsBase = fs ∧ ∃ x,
      ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) t.regs t.mem ∧ t.regs 2 = a ∧
        (∀ s ∈ X, Same s m t.mem) ∧ Same (D, 48) m t.mem := by
  obtain ⟨⟨now, mid, -, slots⟩, pool, list, far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, -, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  have still := now.world.still
  delta reorgHolds reorgWrites at now pool
  have first := list.first
  have size : readLE S.start 0xa685c0#64 8 = 40#64 := elem.read 0 8 40 (by decide)
  have own : Within S.I (0xa685c0#64, 48) := elem.own
  have some : xs.headD L ≠ 0#64 := by
    cases xs with
    | nil => exact some₂
    | cons x _ => exact list.some x (.head _)
  have flag := rt.flag
  have head : Owned (reads G.p) (writes G.p) 8 (xs.headD L, 40) := by
    cases xs with
    | nil => exact (by region : Owned (reads G.p) (writes G.p) 8 (L, 40))
    | cons x _ => exact owned _ (.head _)
  have living := now.live
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  have was := pool
  have call : Changes [(u 4 + 18446744073709551520#64, 96)] m (Btcd.RiscV.storeLE 8 m
      (u 4 + 18446744073709551520#64) 0x7a77df#64) := by region
  have able := now.able
  xgo_keep pool rt.newObject S _ _ _ _ 40 8 with y heap ⟨made, mine, zeros⟩
  replace pool := pool.cons_stores was able (by region) made
  have near : ∀ s ∈ X ++ elements xs, Apart (y 0, 40) s := fun s mem =>
    (pool.away s mem _ (.head _)).symm
  have all := bytes
  clear bytes
  xgo_run
  xgo_meet_keep pool 0x7a7807 [0, 2 ↦ a] with q₁ heap
  replace all := same_all all bytes
  xgo_run
  xgo_meet_keep pool 0x7a782d [0, 2 ↦ a, 6 ↦ L] with q₂ heap
  replace all := same_all all bytes
  xgo_run
  xgo_meet_keep pool 0x7a7850 [0, 2 ↦ a, 6 ↦ L, 7 ↦ xs.headD L] with q₃ heap
  replace all := same_all all bytes
  xgo_run
  xgo_meet_keep pool 0x7a774a [0, 2 ↦ a, 6 ↦ L, 7 ↦ xs.headD L] with q₄ heap
  replace all := same_all all bytes
  obtain ⟨rest, slot, parts, off, apart, grown⟩ := list.front (x := y 0)
    (away_cons (by region) fun s mem => near s (List.mem_append_right _ mem))
    (made.ne_zero (by decide))
  have off₁ : Away (xs.headD L + 8#64, 8) [(L, 8), (L + 16#64, 32), (y 0, 40), (D, 48), (v, 4),
      (i + 24#64, 24), (i + 56#64, 8), (u 4, 8), (u 4 + 8#64, 16),
      (u 4 + 18446744073709551520#64, 96)] := by
    refine away_cons (off _ (by simp)) (away_cons (off _ (by simp)) ?_)
    repeat' first | exact away_nil | refine away_cons ?_ ?_
    all_goals exact link_apart slot (by region) fun s mem =>
      pool.away s (List.mem_append_right _ mem) _ (by simp)
  xgo_run 246
  have still := now.world.still
  have fresh' : Fresh G.base A.mem heap [] (y 0, 40) :=
    (made.chain (old' := []) (fun _ mem => (nomatch mem)) (fun x live => by
      rw [RV64.Go.live_same (List.forall_mem_singleton.mpr (able _ (.head _))) call]
      exact living x live)).last (now.held _ (.head _))
  refine leads_name (fun final => (readLE final L 8 = y 0 ∧
    readLE final (xs.headD L + 8#64) 8 = y 0 ∧
    readLE final (L + 40#64) 8 = readLE m (L + 40#64) 8 + 1#64 ∧
    readLE final (y 0) 8 = xs.headD L ∧ readLE final (y 0 + 8#64) 8 = L ∧
    ElementAt final L (y 0) a ∧
    (xs ≠ [] → readLE final (L + 8#64) 8 = readLE m (L + 8#64) 8)) ∧
    ReorgSlots u i v D L f final ∧ Same (D, 48) m final ∧ Same (i + 56#64, 8) m final ∧
    Changes [(xs.headD L + 8#64, 8), (L, 48), (y 0, 40)] heap final) ⟨?_, ?_, ?_, ?_, ?_⟩
    fun final ⟨⟨one, two, count, next, prev, value, last⟩, slots, empty, index, wrote⟩ => ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun some => ?_⟩
    on_goal 9 => have := apart some
    all_goals simp only [readMemory]
    rfl
  · exact slots.same (by region) (by region) (free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  replace now := now.less (fun t mem => ⟨t, mem, .refl⟩) (fun t mem => ⟨t, mem, .refl⟩)
    (fun t mem => ⟨t, mem, .refl⟩) le_rfl (Nat.add_sub_cancel e G.fee).ge
  have done := walk.front now pool all (by region) fresh' mine wrote index slots
    (q := q₄) (by xgo_midway) one two count next prev value last
  exact .done ⟨rfl, rfl, y 0, done.1, by assumption, done.2, empty⟩

set_option maxRecDepth 65536 in
/-- One round of the loop. It ends at the start of the next round with the parent
of the node, or behind the loop if the node is known to be invalid. -/
theorem leads_attachStep (rt : Runtime G)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (index : Linked G.p BtcdIndexAMD64.image m) (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + G.fee) X L xs vs r m) (few : xs.length < 2 ^ 64)
    (at_ : r 1 = a) (fork : r 0 = f) (some : a ≠ 0#64) (other : a ≠ f)
    (mem : (a + 112#64, 1) ∈ X) (seen : Shown (reads G.p) 1 (a + 112#64, 1))
    (own : Within S.I (a, 8)) (shown : Shown (reads G.p) 8 (a, 8)) :
    Leads G.p G.lib ⟨0x7a7760#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧
      (∀ s ∈ X, Same s m t.mem) ∧ Same (D, 48) m t.mem ∧
        (readLE m (a + 112#64) 1 &&& 12#64 = 0#64 ∧ t.pc = 0x7a7760#64 ∧ t.regs 0 = f ∧
            t.regs 1 = readLE S.start a 8 ∧
            (∃ x, ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) t.regs t.mem) ∨
          readLE m (a + 112#64) 1 &&& 12#64 ≠ 0#64 ∧ t.pc = 0x7a7a40#64 ∧ t.regs 3 = L ∧
            t.regs 2 = xs.headD 0#64 ∧
            ReorgWalk G S A u i v D L f new (e + G.fee) X L xs vs t.regs t.mem) := by
  obtain ⟨⟨now, mid, -, slots⟩, pool, list, far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have still := now.world.still
  have skirts := now.skirts
  have mem' := List.mem_append_left (elements xs) mem
  have readers : readLE m (i + 40#64) 4 = 0#64 := by
    simpa only [BitVec.add_assoc, addLiterals] using free.2.1
  delta reorgHolds reorgWrites at now pool
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  rw [ite_eq_right other.symm]
  xgo_run
  refine leads_readStatus now pool index ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_18 =>
    xgo_next q heap ⟨pool, bytes, status, free⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := by
      have one : Same (i + 24#64, 4) m heap := by region
      have two : Same (i + 44#64, 4) m heap := by region
      exact ⟨(one.read (by region)).trans slots.free.1,
        by simpa only [BitVec.add_assoc, addLiterals] using free,
        (two.read (by region)).trans slots.free.2.2⟩
    replace walk := walk.keep now pool bytes (by region) (by region) (slots.same (by region)
      (by region) lock (by simp only [readMemory])) (by xgo_midway)
    have empty : Same (D, 48) m heap := by region
    have old (s : Word × Nat) (mem : s ∈ X) := bytes s (List.mem_append_left _ mem)
    have now_ : readLE heap (u 4 + 18446744073709551568#64) 8 = a := by simp only [readMemory]
    xgo_run
    refine leads_branch (fun clean => ?_) (fun bad => ?_)
    · refine leads_then (out := fun q final => ∃ x,
        ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) q final ∧ q 2 = a ∧
          (∀ s ∈ X, Same s heap final) ∧ Same (D, 48) heap final) (leads_pushFront rt elem
        code fr
        ⟨{ walk.state with mid := ?_ }, walk.pool, walk.list, walk.far, walk.owned,
          walk.fresh⟩ now_) fun q g heap ⟨x, walk, at_, old', empty'⟩ frozen => ?_
      · xgo_midway
      x_transport frozen
      have still := walk.state.now.world.still
      have forks := walk.state.slots.fork
      obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id walk.state.mid
      simp only [subLiteral] at top base saved
      xgo_run 256
      refine .done ⟨rfl, same_all old old', fun x hit => (empty' x hit).trans (empty x hit),
        .inl ⟨clean_byte.mp clean, rfl, ?_, ?_, x, { walk with state := { walk.state with
          mid := ?_ } }⟩⟩
      · simp only [↓readPut]
      · simp only [↓readPut]
      · xgo_midway
    · have size := walk.list.size
      have first := walk.list.first
      have still := walk.state.now.world.still
      xgo_run 992
      have zero : readLE m (L + 40#64) 8 = 0#64 ↔ xs = [] := by
        rw [list.size, ← List.length_eq_zero_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt few]
        rfl
      by_cases nil : xs = []
      · rw [ite_eq_left (zero.mpr nil)]
        xgo_run 992
        refine .done ⟨rfl, old, empty, .inr ⟨fun no => bad (clean_byte.mpr no), rfl, ?_, ?_, { walk
            with state := { walk.state with
          mid := ?_ } }⟩⟩
        on_goal 3 => xgo_midway
        all_goals simp only [↓readPut, nil, List.headD_nil]
      · rw [ite_eq_right fun no => nil (zero.mp no)]
        have head : xs.headD L = xs.headD 0#64 := by
          cases xs with
          | nil => exact absurd rfl nil
          | cons x _ => rfl
        xgo_run 992
        refine .done ⟨rfl, old, empty, .inr ⟨fun no => bad (clean_byte.mpr no), rfl, ?_, ?_, { walk
            with state := { walk.state with
          mid := ?_ } }⟩⟩
        on_goal 3 => xgo_midway
        all_goals simp only [↓readPut]
        exact list.first.trans head
  all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The rest of the loop. The first `k` nodes are in the list, and the other `d`
nodes follow. -/
theorem leads_attach (rt : Runtime G)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (index : Linked G.p BtcdIndexAMD64.image m) (fr : ReorgFrame G S A u i v D L)
    (path : Above G.base S a f n)
    (bytes : ∀ j < n, (back S a j + 112#64, 1) ∈ X ∧
      Shown (reads G.p) 1 (back S a j + 112#64, 1)) (d : Nat) (sum : k + d = n)
    (walk : ReorgWalk G S A u i v D L f new (e + d * G.fee) X L xs (climb S a k) r m)
    (at_ : r 1 = back S a k) (fork : r 0 = f) (before : ∀ j < k, Clean m (back S a j)) :
    Leads G.p G.lib ⟨0x7a7760#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧
      (∀ s ∈ X, Same s m t.mem) ∧ Same (D, 48) m t.mem ∧
        ((∀ j < n, Clean m (back S a j)) ∧ t.pc = 0x7a78ba#64 ∧
            (∃ ys, ReorgWalk G S A u i v D L f new e X L ys (climb S a n) t.regs t.mem) ∨
          ∃ j < n, ¬Clean m (back S a j) ∧ (∀ i < j, Clean m (back S a i)) ∧
            t.pc = 0x7a7a40#64 ∧ t.regs 3 = L ∧ ∃ ys, t.regs 2 = ys.headD 0#64 ∧
              ReorgWalk G S A u i v D L f new e X L ys (climb S a j) t.regs t.mem) := by
  induction d generalizing k xs r g m with
  | zero =>
    obtain rfl : k = n := sum
    rw [Nat.zero_mul, Nat.add_zero] at walk
    rw [path.last] at at_
    have still := walk.state.now.world.still
    obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id walk.state.mid
    simp only [subLiteral] at top base saved
    xgo_run
    rw [ite_eq_right path.real]
    xgo_run 602
    refine .done ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, .inl ⟨before, rfl, xs,
      { walk with state := { walk.state with mid := ?_ } }⟩⟩
    · xgo_midway
  | succ d ih =>
    have lt : k < n := by omega
    obtain ⟨mem, seen⟩ := bytes k lt
    have few := path.few
    have size : xs.length = k := by
      rw [walk.list.values.length_eq, climb, List.length_map, List.length_reverse,
        List.length_range]
    refine ((leads_attachStep rt elem code index fr (e := e + d * G.fee)
      (walk.cheaper (by rw [Nat.succ_mul]; omega)) (by omega) at_ fork (path.some k lt)
      (path.other k lt) mem seen (path.own k lt) (path.shown k lt)).frozen G.keep).bind
        fun t both => ?_
    obtain ⟨_, q, g', heap, seg⟩ := t
    obtain ⟨⟨rfl, old, empty, ⟨clean, rfl, fork, at_, x, walk⟩ | ⟨bad, rfl, list, at_, walk⟩⟩,
      frozen⟩ := both
    · have same (j : Nat) (lt : j < n) : Clean heap (back S a j) ↔ Clean m (back S a j) := by
        rw [Clean, Clean, (old _ (bytes j lt).1).read .refl]
      change Frozen (user G.p) m heap at frozen
      x_transport frozen
      have rest := ih (r := q) (g := g') (m := heap) code index (k := k + 1) (by omega)
        (climb_succ S a k ▸ walk)
        (at_.trans (back_next a k)) fork fun j lt => by
          rw [same j (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact before j lt
          · exact clean
      refine rest.bind fun t ⟨tls, old', empty', out⟩ => .done ⟨tls, same_all old old',
        fun x hit => (empty' x hit).trans (empty x hit), ?_⟩
      rcases out with ⟨all, out⟩ | ⟨j, lt, bad, all, out⟩
      · exact .inl ⟨fun j lt => (same j lt).mp (all j lt), out⟩
      · exact .inr ⟨j, lt, fun no => bad ((same j lt).mpr no),
          fun i less => (same i (by omega)).mp (all i less), out⟩
    · exact .done ⟨rfl, old, empty, .inr ⟨k, by omega, bad, before, rfl, list, xs, at_,
        walk.cheaper (by omega)⟩⟩

end BtcLean.Impl.ISA.X86.Chain
