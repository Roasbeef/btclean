import BtcLean.Impl.ISA.RV64.Chain.Received.Drain
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedCandidates
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedChildren
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedEnd
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedPop
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedState
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedUpdate
import BtcLean.Impl.ISA.RV64.Chain.Received.Retree

/-!
  # The loop of `ReceivedBlockTransactions` of Core on RV64

  The loop takes a block from the queue, gives it its number of transactions and its arrival
  number, offers it to the `Chainstate` as a candidate for the best chain and puts the blocks
  that wait for it at the end of the queue.

  Checked claims:
  * `leads_receivedLoop`: the loop ends. It takes the blocks of `drain`, in that order, and it
    leaves the blocks of `stuck` in the map.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell f g u2 : Word}
  {own key val : Word → Word} {post : State → Prop} {c t0 : Nat}

set_option maxRecDepth 65536 in
/-- From the start of an iteration with the block `x` in hand, the loop takes the blocks `drain`
tells and then continues with the return of the function. Each of these blocks gets its number of
transactions and the next arrival number, and it becomes a candidate unless it comes before the
tip of the active chain. The blocks `stuck` tells are left in the map. -/
theorem leads_receivedLoop (cover : TipCover p lib H) :
    ∀ (K : ChainPlace) (V : ChainView) (t : Shape) (s : DequeShape) (x : Word) (q : List Word)
      (n : Nat) (u : Nat → Word) (m : Memory),
    ReceivedCalls p lib H K c → K.chainman + 2600#64 ≠ 0#64 →
    ReceivedState p lib H f g u2 own key val K V t s x q n m → Host p lib cell m →
    ChainCode p m → Owned p.readable p.writable 16 (u2 - 4272#64, 4672) →
    (∃ k, H.room m (k + (1 + q.length + t.list.length) * (c + 1 + t0 * c))) →
    t.list.length ≤ t0 → u 2 = u2 → u 9 = x → u 13 = K.tree.txs x →
    u 19 = K.chainman + 4096#64 → u 20 = K.chainman + 2600#64 → u 21 = K.chainman →
    u 22 = K.chainman + 2592#64 → u 23 = u2 + 184#64 → u 24 = u2 + 160#64 →
    (∀ (v : Nat → Word) (fin : Memory) (W : ChainView) (t' : Shape) (gone : List (Word × Nat)),
      let D := drain (t.list.map fun a => (key a, val a)) (x :: q)
      let K' := K.numbers (counted own K.tree.prev K.tree.txs D)
        (numbered K.tree.ranks.turn n D)
      let X := pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail
      SelectionAt p H (u2 - 4272#64, 4672) K' W fin →
      W = { V with tips := W.tips, key := W.key } →
      (∀ y, y ∈ W.tips.list.map W.key ↔
        y ∈ V.tips.list.map V.key ∨ y ∈ D ∧ ¬Behind K' V y) →
      PairsAt p H (K.chainman + 2600#64) t' key val fin →
      (t'.list.map fun a => (key a, val a)) =
        stuck (t.list.map fun a => (key a, val a)) (x :: q) →
      readLE fin (K.chainman + 2600#64 + 32#64) 8 = BitVec.ofNat 64 t'.list.length →
      readLE fin (K.chainman + 3220#64) 4 = BitVec.ofNat 64 (n + D.length) →
      Since H gone (receivedParts (u2 - 4272#64, 4672) K V X)
        ((1 + q.length + t.list.length) * (c + 1 + t0 * c)) m fin →
      (∀ r ∈ gone, 0 < r.2 ∧ Anew H X m r) →
      (∀ y ∈ K.known, Copy m fin (y + 28#64) (y + 28#64) 52) →
      Copy m fin (u2 + 296#64) (u2 + 296#64) 104 → Frozen p m fin → v 2 = u2 →
      Keeps [3, 4, 25, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 838#64, v, fin⟩ post) →
    Leads p lib ⟨coreRV64ReceivedBlockBase + 466#64, u, m⟩ post := by
  intro K V t s x q n u m
  induction size : q.length + t.list.length using Nat.strong_induction_on
    generalizing K V t s x q n u m with
  | _ size ih =>
  intro calls live state host code stack room most base u9 u13 u19 u20 u21 u22 u23 u24 next
  have here := state.selection
  have around := state.around
  have few := state.few
  have short := state.short
  obtain ⟨known, fresh, owned, writable⟩ := state.blocks x (.head _)
  have xpart : (x, 152) ∈ selectionParts (u2 - 4272#64, 4672) K V := by
    simp [selectionParts, known]
  have spart : (u2 - 4272#64, 4672) ∈ selectionParts (u2 - 4272#64, 4672) K V := .head _
  obtain ⟨_, _, _, s4, s5, s6⟩ := here.below
  have xoff : Apart (x, 152) (K.chainman + 3220#64, 4) := (around.fixed _ xpart).1.symm
  have old := here.entries x known
  have parent : K.tree.prev x ≠ 0#64 → Shown p.readable 8 (K.tree.prev x + 80#64, 8) ∧
      readLE m (K.tree.prev x + 80#64) 8 = K.tree.txs (K.tree.prev x) := fun some => by
    have entry := here.entries _ (state.prev x (.head _) some)
    have shown := entry.shown
    exact ⟨by region, entry.txs⟩
  refine leads_receivedUpdate (T := K.tree.txs) (chainman := K.chainman) (x := x)
    (ntx := own x) (prev := K.tree.prev x) (seq := BitVec.ofNat 64 n) host code u9 u13 u19
    writable around.write xoff owned old.prev parent state.first state.counter
    fun v fin changes total turn counted' v10 v11 kept => ?_
  -- The entry and the counter have changed.
  obtain ⟨mid, first, second, agree⟩ := Changes.split
    (rs := [(x + 80#64, 8), (x + 140#64, 4)]) (ss := [(K.chainman + 3220#64, 4)]) changes
  have inside : ∀ q ∈ [(x + 80#64, 8), (x + 140#64, 4)], Part q (x, 152) :=
    List.forall_mem_cons.mpr ⟨.at_ (s := (x, 152)) 80#64 8 (Nat.le_of_ble_eq_true rfl),
      List.forall_mem_singleton.mpr
        (.at_ (s := (x, 152)) 140#64 4 (Nat.le_of_ble_eq_true rfl))⟩
  have whole : Changes [(x, 152)] m mid :=
    changes_parts first fun q mem => ⟨_, .head _, inside q mem⟩
  have mine : H.Owned m x 152 := here.used _ xpart
  have one : Since H [] [(x, 152)] 0 m mid :=
    .changes whole (List.forall_mem_singleton.mpr mine)
  have two : Since H [] [(K.chainman + 3220#64, 4)] 0 mid fin :=
    .changes second (List.forall_mem_singleton.mpr (one.owned around.counter))
  have step : Since H [] [(x, 152), (K.chainman + 3220#64, 4)] 0 m fin :=
    (one.parts (T := [(x, 152), (K.chainman + 3220#64, 4)])
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans two (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
  have frozen : Frozen p m fin := by
    have coarse : Changes [(x, 152), (K.chainman + 3220#64, 4)] m fin :=
      changes_parts changes (List.forall_mem_cons.mpr
        ⟨⟨_, .head _, inside _ (.head _)⟩, List.forall_mem_cons.mpr
          ⟨⟨_, .head _, inside _ (.tail _ (.head _))⟩,
            List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩⟩)
    exact changes_frozen coarse (List.forall_mem_cons.mpr
      ⟨writable.write, List.forall_mem_singleton.mpr around.write.write⟩)
  -- The number of transactions and the arrival number of `x`.
  have small : n < 2 ^ 31 := by omega
  have entryCopy (o k : Nat) (low : o + k ≤ 80 ∨ 88 ≤ o) (high : o + k ≤ 140 ∨ 144 ≤ o)
      (fit : o + k ≤ 152) : Copy m mid (x + BitVec.ofNat 64 o) (x + BitVec.ofNat 64 o) k := by
    refine changes_copy first (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩)
    · rcases low with low | low
      · exact slice_apart (a := x) (o := o) (k := k) (q := 80) (j := 8) low (by omega)
      · exact (slice_apart (a := x) (o := 80) (k := 8) (q := o) (j := k) low (by omega)).symm
    · rcases high with high | high
      · exact slice_apart (a := x) (o := o) (k := k) (q := 140) (j := 4) high (by omega)
      · exact (slice_apart (a := x) (o := 140) (k := 4) (q := o) (j := k) high (by omega)).symm
  have counterOff (o k : Nat) (fit : o + k ≤ 152) :
      readLE mid (x + BitVec.ofNat 64 o) k = readLE fin (x + BitVec.ofNat 64 o) k := by
    have part : Part (x + BitVec.ofNat 64 o, k) (x, 152) :=
      .at_ (s := (x, 152)) (BitVec.ofNat 64 o) k (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    exact (read_copied (changes_copy second
      (List.forall_mem_singleton.mpr (xoff.mono part).symm))).symm
  obtain ⟨E, hE⟩ : ∃ E : BlockTree, E =
      (K.numbers (Function.update K.tree.txs x (countAt own K.tree.prev K.tree.txs x))
        (Function.update K.tree.ranks.turn x n)).tree := ⟨_, rfl⟩
  have entry : TreeEntryAt p E (V.status x) x mid := by
    subst hE
    refine
      { shown := old.shown
        own := old.own
        prev := (read_copied (entryCopy 8 8 (by decide) (by decide) (by decide))).trans old.prev
        height := (read_copied (entryCopy 24 4 (by decide) (by decide) (by decide))).trans
          old.height
        txs := ?_
        status := (read_copied (entryCopy 88 4 (by decide) (by decide) (by decide))).trans
          old.status
        rank := ⟨old.rank.shown, ?_, ?_⟩ }
    · refine (counterOff 80 8 (by decide)).trans (total.trans ?_)
      change countAt own K.tree.prev K.tree.txs x =
        Function.update K.tree.txs x (countAt own K.tree.prev K.tree.txs x) x
      rw [Function.update_self]
    · change number mid (x + 40#64) 32 = K.tree.ranks.work x
      rw [← old.rank.work]
      exact (entryCopy 40 32 (by decide) (by decide) (by decide)).number
    · change sequence mid x = Function.update K.tree.ranks.turn x (n : Int) x
      have value : readLE mid (x + 140#64) 4 = BitVec.ofNat 64 n :=
        (counterOff 140 4 (by decide)).trans turn
      rw [Function.update_self, sequence, value,
        BitVec.toInt_eq_toNat_of_lt (by
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      congr 1
      omega
  have here1 := here.retree (e := x) (E := E) known fresh (by rw [hE]; rfl) (by rw [hE]; rfl)
    (by rw [hE]; rfl) (fun a ne => by rw [hE]; exact Function.update_of_ne ne ..)
    (fun a ne => by rw [hE]; exact Function.update_of_ne ne ..) whole entry
  have same : (fun a => if a = x then V.status x else V.status a) = V.status := by
    funext a
    split
    · next is => rw [is]
    · rfl
  rw [same] at here1
  subst hE
  obtain ⟨K1, hK1⟩ : ∃ K1 : ChainPlace, K1 = K.numbers
      (Function.update K.tree.txs x (countAt own K.tree.prev K.tree.txs x))
      (Function.update K.tree.ranks.turn x n) := ⟨_, rfl⟩
  have state1 : K1.state = K.state := by rw [hK1]; rfl
  have chainman1 : K1.chainman = K.chainman := by rw [hK1]; rfl
  have manager1 : K1.manager = K.manager := by rw [hK1]; rfl
  have known1 : K1.known = K.known := by rw [hK1]; rfl
  have parts1 : selectionParts (u2 - 4272#64, 4672) K1 V =
      selectionParts (u2 - 4272#64, 4672) K V := by rw [hK1]; rfl
  have here1' : SelectionAt p H (u2 - 4272#64, 4672) K1 V mid := by rw [hK1]; exact here1
  have here2 : SelectionAt p H (u2 - 4272#64, 4672) K1 V fin :=
    here1'.aside two (List.forall_mem_singleton.mpr (.inr fun r mem =>
      (around.fixed r (parts1 ▸ mem)).1))
  -- The queue, the map and the other data after these stores.
  have header : Part (u2 + 184#64, 80) (u2 - 4272#64, 4672) := by region
  have writes1 : ∀ q ∈ [(x, 152), (K.chainman + 3220#64, 4)],
      Apart q (u2 - 4272#64, 4672) ∧
        ∀ a ∈ pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail,
          Apart q a :=
    List.forall_mem_cons.mpr ⟨⟨(s6 x known).symm, fun a mem => (around.aside a mem _ xpart).symm⟩,
      List.forall_mem_singleton.mpr
        ⟨(around.fixed _ spart).1, fun a mem => (around.clear a mem).2.1.symm⟩⟩
  have queue1 := state.queue.since step (by simp) fun q mem b within =>
    deque_apart (W := q) (Q := q) (d := u2 + 184#64) (s := s)
      (fun r inside => (writes1 q mem).2 r (List.mem_append_right _ inside)) .refl
      ((writes1 q mem).1.mono_right header) b within
  have map1 := state.map.since step (by simp) fun q mem b within =>
    (writes1 q mem).2 b (List.mem_append_left _ within)
  have entries1 : ∀ y ∈ K.known, Copy m fin (y + 28#64) (y + 28#64) 52 := by
    intro y mem
    have part : Part (y + 28#64, 52) (y, 152) :=
      .at_ (s := (y, 152)) 28#64 52 (Nat.le_of_ble_eq_true rfl)
    have yoff : Apart (K.chainman + 3220#64, 4) (y + 28#64, 52) :=
      (around.fixed (y, 152) (by simp [selectionParts, mem])).1.mono_right part
    refine changes_copy changes (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨?_, List.forall_mem_singleton.mpr yoff⟩⟩)
    all_goals by_cases is : y = x
    · subst is
      exact slice_apart (a := y) (o := 28) (k := 52) (q := 80) (j := 8) (by decide) (by decide)
    · have pair : Apart (x, 152) (y, 152) := by
        have turns : Std.Symm fun a b : Word => Apart (a, 152) (b, 152) :=
          ⟨fun _ _ gap => gap.symm⟩
        exact here.beside.2.2.2.2.2.forall known mem (Ne.symm is)
      exact (pair.mono (inside _ (.head _))).mono_right part
    · subst is
      exact slice_apart (a := y) (o := 28) (k := 52) (q := 140) (j := 4) (by decide) (by decide)
    · have pair : Apart (x, 152) (y, 152) := by
        have turns : Std.Symm fun a b : Word => Apart (a, 152) (b, 152) :=
          ⟨fun _ _ gap => gap.symm⟩
        exact here.beside.2.2.2.2.2.forall known mem (Ne.symm is)
      exact (pair.mono (inside _ (.tail _ (.head _)))).mono_right part
  have pointer1 : Copy m fin (K.chainman + 16#64) (K.chainman + 16#64) 8 :=
    step.copy around.pointer fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (around.fixed _ xpart).2.symm
      obtain rfl := List.mem_singleton.mp mem
      exact slice_apart (a := K.chainman) (o := 16) (k := 8) (q := 3220) (j := 4) (by decide)
        (by decide)
  have around1 : ReceivedSite p lib H f g (u2 - 4272#64, 4672) K1 V
      (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail) fin :=
    { site :=
        { code := around.site.code.frozen frozen
          lock := around.site.lock.frozen frozen
          taken := step.owned around.site.taken
          off := fun b mem => around.site.off b (parts1 ▸ mem)
          shown := chainman1 ▸ around.site.shown
          above := chainman1 ▸ around.site.above
          beside := chainman1 ▸ around.site.beside
          value := by
            rw [chainman1, state1, read_copied pointer1]
            exact around.site.value
          alive := state1 ▸ around.site.alive }
      pointer := chainman1 ▸ step.owned around.pointer
      write := chainman1 ▸ around.write
      counter := chainman1 ▸ step.owned around.counter
      fixed := fun b mem => chainman1 ▸ around.fixed b (parts1 ▸ mem)
      locked := chainman1 ▸ around.locked
      held := fun a mem => step.owned (around.held a mem)
      clear := fun a mem => chainman1 ▸ around.clear a mem
      aside := fun a mem b within => around.aside a mem b (parts1 ▸ within) }
  -- The candidate.
  have v2 : v 2 = u2 := (kept 2 (by decide)).trans base
  have pending : ∀ k, V.active.getLast? = some k → k ∈ K1.known := fun k last =>
    known1 ▸ (state.tip k last).1
  have split : (1 + q.length + t.list.length) * (c + 1 + t0 * c) =
      (c + 1 + t0 * c) + (q.length + t.list.length) * (c + 1 + t0 * c) := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  have children : t.list.length * c ≤ t0 * c := Nat.mul_le_mul_right c most
  have room1 : ∃ k, H.room fin (k + c + 1) := room.imp fun k all => by
    have := step.room _ (show H.room m (k + (1 + q.length + t.list.length) * (c + 1 + t0 * c) + 0)
      by simpa using all)
    refine room_fewer (n := t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) ?_
    rw [split] at this
    rwa [show k + c + 1 + (t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) =
      k + (c + 1 + t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) by omega]
  have calls1 : ReceivedCalls p lib H K1 c := by
    rw [hK1]
    exact ⟨calls.lists, calls.ranges, calls.pushes, calls.clears, calls.emplaces⟩
  refine leads_receivedCandidates (K := K1) (V := V) (x := x) (f := f) (g := g) calls1 cover
    (host.frozen frozen) (code.frozen frozen) (by rw [v2]; exact stack)
    (by rw [v2]; exact here2) (by rw [v2]; exact around1.site) around1.pointer
    (known1 ▸ known) pending room1 ((kept 9 (by decide)).trans u9)
    (by rw [v10, v2, u24]) (by rw [v11, u21, chainman1])
    fun w fin2 W here3 answer step3 frozen3 w2 kept3 => ?_
  rw [v2] at here3 step3
  have view : W = { V with tips := W.tips, key := W.key } := by
    rcases answer with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have activeSame : W.active = V.active := by rw [view]
  have changedSame : W.changed = V.changed := by rw [view]
  have tipsNow : ∀ y, y ∈ W.tips.list.map W.key ↔
      y ∈ V.tips.list.map V.key ∨ y = x ∧ ¬Behind K1 V x := by
    intro y
    rcases answer with ⟨behind, rfl⟩ | ⟨ahead, more⟩
    · exact ⟨.inl, fun one => one.elim id fun both => absurd behind both.2⟩
    · rw [more.mem]
      exact ⟨fun one => one.elim (fun is => .inr ⟨is, ahead⟩) .inl,
        fun one => one.elim .inr fun both => .inl both.1⟩
  have newTips : ∀ b ∈ setParts (K1.state + 160#64) W.tips.list,
      b ∈ setParts (K1.state + 160#64) V.tips.list ∨ Unused H fin b := by
    rcases answer with ⟨_, rfl⟩ | ⟨_, T, key', rfl, one⟩
    · exact fun _ mem => .inl mem
    rcases one with ⟨_, rfl, _⟩ | ⟨_, _, a, perm, new⟩
    · exact fun _ mem => .inl mem
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (.head _)
    obtain ⟨y, among, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp (perm.mem_iff.mp among) with rfl | among
    · exact .inr new
    · exact .inl (.tail _ (List.mem_map_of_mem (f := fun x => (x, 40)) among))
  have listed : ∀ q ∈ (u2 - 4272#64, 4272) :: (u2 + 160#64, 24) :: (mainLock, 40) ::
      setParts (K1.state + 160#64) V.tips.list,
      Part q (u2 - 4272#64, 4672) ∨ q = (mainLock, 40) ∨
        q ∈ setParts (K1.state + 160#64) V.tips.list := by
    refine List.forall_mem_cons.mpr ⟨.inl (by region), List.forall_mem_cons.mpr
      ⟨.inl (by region), List.forall_mem_cons.mpr ⟨.inr (.inl rfl), fun q mem => .inr (.inr mem)⟩⟩⟩
  have writes3 : ∀ q ∈ (u2 - 4272#64, 4272) :: (u2 + 160#64, 24) :: (mainLock, 40) ::
      setParts (K1.state + 160#64) V.tips.list,
      Part q (u2 - 4272#64, 4672) ∨
        q ∈ pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail ∨
          q = (mainLock, 40) ∨ q ∈ setParts (K1.state + 160#64) V.tips.list :=
    fun q mem => (listed q mem).imp_right .inr
  have gone0 : ∀ r ∈ ([] : List (Word × Nat)),
      Anew H (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail)
        fin r := by simp
  have added : ∀ b ∈ selectionParts (u2 - 4272#64, 4672) K1 W,
      b ∈ selectionParts (u2 - 4272#64, 4672) K1 V ∨ Unused H fin b := by
    rcases answer with ⟨_, rfl⟩ | ⟨_, more⟩
    · exact fun _ mem => .inl mem
    · exact WithTip.parts more
  have around2 : ReceivedSite p lib H f g (u2 - 4272#64, 4672) K1 W
      (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail) fin2 :=
    around1.across here2 step3 frozen3 gone0 writes3 (step3.owned around1.site.taken)
      (step3.owned around1.pointer) (step3.owned around1.counter) rfl rfl added
      (fun a mem => .inl mem) (fun a mem => step3.owned (around1.held a mem))
      (.inr fun a mem => mem)
  have ⟨entries3, pointer3, counter3⟩ := around1.kept here2 step3 gone0 writes3
  -- What the step keeps in the frame and in the map and the queue.
  obtain ⟨_, _, _, t4, _, _⟩ := here2.below
  have clear3 : ∀ q ∈ (u2 - 4272#64, 4272) :: (u2 + 160#64, 24) :: (mainLock, 40) ::
      setParts (K1.state + 160#64) V.tips.list, ∀ a n, Part (a, n) (u2 - 4272#64, 4672) →
      Apart (u2 - 4272#64, 4272) (a, n) → Apart (u2 + 160#64, 24) (a, n) → Apart q (a, n) := by
    intro q mem a n part low low'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact low
    rcases List.mem_cons.mp mem with rfl | mem
    · exact low'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (around1.site.off _ (.head _)).mono_right part
    · exact (t4 q mem).symm.mono_right part
  have frame3 (a : Word) (n : Nat) (part : Part (a, n) (u2 - 4272#64, 4672))
      (low : Apart (u2 - 4272#64, 4272) (a, n)) (low' : Apart (u2 + 160#64, 24) (a, n)) :
      Copy fin fin2 a a n :=
    step3.copy (used_part (here2.used _ (.head _)) part) fun q mem =>
      clear3 q mem a n part low low'
  have away3 : ∀ q ∈ (u2 - 4272#64, 4272) :: (u2 + 160#64, 24) :: (mainLock, 40) ::
      setParts (K1.state + 160#64) V.tips.list,
      ∀ a ∈ pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail,
        Apart q a := by
    intro q mem a within
    have off := around1.aside a within _ (.head _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (off.mono_right (by region : Part (u2 - 4272#64, 4272) (u2 - 4272#64, 4672))).symm
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (off.mono_right (by region : Part (u2 + 160#64, 24) (u2 - 4272#64, 4672))).symm
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (around1.clear a within).2.2.symm
    · exact (around1.aside a within q (by simp [selectionParts, mem])).symm
  have queue2 := queue1.since step3 (by simp) fun q mem b within =>
    deque_apart (W := q) (Q := q) (d := u2 + 184#64) (s := s)
      (fun r inside => away3 q mem r (List.mem_append_right _ inside)) .refl
      (clear3 q mem _ _ header (by region) (by region)) b within
  have map2 := map1.since step3 (by simp) fun q mem b within =>
    away3 q mem b (List.mem_append_left _ within)
  have number2 : readLE fin2 (K.chainman + 2600#64 + 32#64) 8 =
      BitVec.ofNat 64 t.list.length := by
    have object : Copy fin fin2 (K.chainman + 2600#64) (K.chainman + 2600#64) 40 :=
      step3.copy map1.taken fun q mem => away3 q mem _ (List.mem_append_left _ (.head _))
    refine (read_copied (copy_slice (o := 32) (k := 8) object (by decide))).trans ?_
    have := read_copied (step.copy state.map.taken fun q mem =>
      (writes1 q mem).2 _ (List.mem_append_left _ (.head _)))
    have header' := step.copy state.map.taken fun q mem =>
      (writes1 q mem).2 _ (List.mem_append_left _ (.head _))
    exact (read_copied (copy_slice (o := 32) (k := 8) header' (by decide))).trans state.count
  have w2' : w 2 = u2 := w2.trans v2
  have regs : ∀ i ∈ [3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 27], w i = u i := fun i mem =>
    (kept3 i mem).trans (kept i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega))
  have block2 : readLE fin2 (u2 + 48#64) 8 = x := by
    have part : Part (u2 + 48#64, 8) (u2 - 4272#64, 4672) := by region
    have frame1 : Copy m fin (u2 + 48#64) (u2 + 48#64) 8 :=
      step.copy (used_part (here.used _ spart) part) fun q mem =>
        (writes1 q mem).1.mono_right part
    exact (read_copied (frame3 _ _ part (by region) (by region))).trans
      ((read_copied frame1).trans state.block)
  have map2nodup : t.list.Nodup := (List.nodup_cons.mp state.nodup).2.of_append_right.of_map _
  have taken2 : H.Owned fin2 (u2 - 4160#64) 4560 :=
    used_part (here3.used _ (.head _)) (by region : Part (u2 - 4160#64, 4560) (u2 - 4272#64, 4672))
  have far2 : ∀ r ∈ (dequeParts (u2 + 184#64) s).tail, Apart (u2 - 4160#64, 4560) r :=
    fun r mem => ((around2.aside r (List.mem_append_right _ mem) _ (.head _)).mono_right
      (by region : Part (u2 - 4160#64, 4560) (u2 - 4272#64, 4672))).symm
  have gap2 : ∀ r ∈ pairParts (K.chainman + 2600#64) t.list, Apart (u2 - 4160#64, 4560) r :=
    fun r mem => ((around2.aside r (List.mem_append_left _ mem) _ (.head _)).mono_right
      (by region : Part (u2 - 4160#64, 4560) (u2 - 4272#64, 4672))).symm
  have cross2 : ∀ a ∈ pairParts (K.chainman + 2600#64) t.list,
      ∀ b ∈ dequeParts (u2 + 184#64) s, Apart a b := fun a within b mem =>
    deque_apart (W := a) (Q := a) (d := u2 + 184#64) (s := s) (state.cross a within) .refl
      ((around2.aside a (List.mem_append_left _ within) _ (.head _)).mono_right header) b mem
  have room2 : ∃ k, H.room fin2 (k + t.list.length * c) := room.imp fun k all => by
    have := step3.room _ (step.room _ (show H.room m
      (k + (t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) + (c + 1) + 0) by
        rw [split] at all
        rwa [Nat.add_zero, show k + (t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) +
          (c + 1) = k + (c + 1 + t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) by
          omega]))
    refine room_fewer (n := t0 * c - t.list.length * c +
      (q.length + t.list.length) * (c + 1 + t0 * c)) ?_
    rwa [show k + t.list.length * c + (t0 * c - t.list.length * c +
      (q.length + t.list.length) * (c + 1 + t0 * c)) =
      k + (t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) by omega]
  -- The blocks that waited for `x`.
  have both : Frozen p m fin2 := frozen.trans frozen3
  refine leads_receivedChildren (K := K1) (x := x) (chainman := K.chainman)
    (cnt := BitVec.ofNat 64 t.list.length) (s := s) (t := t) (q := q) (key := key) (val := val)
    calls1 cover live (host.frozen both) (code.frozen both)
    (by rw [w2']; exact (by region : Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
    (by rw [w2']; exact taken2) (by rw [w2']; exact queue2) (by rw [w2']; exact far2) map2
    (by rw [w2']; exact gap2) (by rw [w2']; exact cross2) (by rw [w2']; exact block2) number2
    room2 (by omega) state.small ((regs 19 (by decide)).trans u19)
    ((regs 20 (by decide)).trans u20) ((regs 22 (by decide)).trans u22)
    (by rw [w2']; exact (regs 23 (by decide)).trans u23)
    fun v3 fin3 s' t' gone xs ys zs order less equal more queue3 offset small' order' map3
      number3 parts3 gone3 step4 frozen4 v18 kept4 => ?_
  rw [w2'] at queue3 parts3 step4
  have ⟨waiting, rest⟩ := split_waiting (e := x) key val less equal more
  rw [← order] at waiting rest
  rw [← order'] at rest
  -- What is left in the map and in the queue.
  have sub : t'.list.Sublist t.list := by
    rw [order, order', List.append_assoc]
    exact (List.sublist_append_right ys zs).append_left xs
  have subset : ∀ r ∈ pairParts (K.chainman + 2600#64) t'.list,
      r ∈ pairParts (K.chainman + 2600#64) t.list := fun r mem =>
    ((sub.map fun x => (x, 48)).cons_cons _).mem mem
  have length : t.list.length = t'.list.length + ys.length := by
    rw [order, order']
    simp only [List.length_append]
    omega
  have ynodes : ∀ y ∈ ys, (y, 48) ∈ pairParts (K.chainman + 2600#64) t.list := fun y mem =>
    pair_part (by rw [order]; exact List.mem_append_left _ (List.mem_append_right _ mem))
  have freed : ∀ r ∈ gone,
      Anew H (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail)
        fin2 r := fun r mem =>
    Anew.later (Since.refl (S := [])) (gone3 r mem).2 (List.forall_mem_cons.mpr
      ⟨.of_part (List.mem_append_right _ (.head _)) .refl, fun a inside => by
        obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
        exact .of_part (List.mem_append_left _ (ynodes y one)) .refl⟩) (by simp)
  have writes4 : ∀ q ∈ (u2 + 128#64, 16) :: (u2 - 4096#64, 4096) ::
      (dequeParts (u2 + 184#64) s ++ pairParts (K.chainman + 2600#64) t.list),
      Part q (u2 - 4272#64, 4672) ∨
        q ∈ pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail := by
    refine List.forall_mem_cons.mpr ⟨.inl (by region), List.forall_mem_cons.mpr
      ⟨.inl (by region), fun q mem => ?_⟩⟩
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl header
      · exact .inr (List.mem_append_right _ mem)
    · exact .inr (List.mem_append_left _ mem)
  have writes4' := fun q mem => (writes4 q mem).imp_right
    (Or.inl (b := q = (mainLock, 40) ∨ q ∈ setParts (K1.state + 160#64) W.tips.list))
  have ⟨entries4, pointer4, counter4⟩ := around2.kept here3 step4 freed writes4'
  have still {a : Word} {n : Nat} (held : H.Owned fin2 a n)
      (gap : ∀ x ∈ pairParts (K.chainman + 2600#64) t.list ++
        (dequeParts (u2 + 184#64) s).tail, Apart x (a, n)) : H.Owned fin3 a n :=
    fun i lt => step4.used _ (held i lt) (outside_iff.mpr fun r mem hit =>
      (freed r mem).apart held gap _ hit (hits_offset lt))
  have positive : ∀ r ∈ gone, 0 < r.2 := fun r mem => (gone3 r mem).1
  have here4 : SelectionAt p H (u2 - 4272#64, 4672) K1 W fin3 := by
    refine here3.across step4 positive (fun b mem r own' =>
      (freed b mem).apart (here3.used r own') fun a within => around2.aside a within r own')
      fun q mem => (writes4 q mem).imp_right fun within r own' => around2.aside q within r own'
  have parts4 : ∀ a ∈ pairParts (K.chainman + 2600#64) t'.list ++
      (dequeParts (u2 + 184#64) s').tail,
      a ∈ pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail ∨
        Anew H (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail)
          fin2 a := by
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (List.mem_append_left _ (subset a mem))
    rcases queue3.tail_from parts3 a mem with old' | new
    · exact .inl (List.mem_append_right _ old')
    · exact .inr (Anew.later (Since.refl (S := [])) new freed (by simp))
  have held4 : ∀ a ∈ pairParts (K.chainman + 2600#64) t'.list ++
      (dequeParts (u2 + 184#64) s').tail, H.Owned fin3 a.1 a.2 := by
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact map3.used a mem
    · exact queue3.used a (List.mem_of_mem_tail mem)
  have around3 : ReceivedSite p lib H f g (u2 - 4272#64, 4672) K1 W
      (pairParts (K.chainman + 2600#64) t'.list ++ (dequeParts (u2 + 184#64) s').tail) fin3 :=
    around2.across here3 step4 frozen4 freed writes4'
      (still around2.site.taken fun a mem => (around2.clear a mem).2.2)
      (still around2.pointer fun a mem => (around2.clear a mem).1)
      (still around2.counter fun a mem => (around2.clear a mem).2.1) rfl rfl
      (fun b mem => .inl mem) parts4 held4 (.inl fun b mem => mem)
  have cross4 : ∀ a ∈ pairParts (K.chainman + 2600#64) t'.list,
      ∀ b ∈ (dequeParts (u2 + 184#64) s').tail, Apart a b := by
    intro a within b mem
    rcases queue3.tail_from parts3 b mem with old' | new
    · exact state.cross a (subset a within) b old'
    have held : H.Owned fin2 a.1 a.2 := map2.used a (subset a within)
    refine (new.apart (a := a.1) (n := a.2) (map3.used a within |> fun _ => ?_) ?_).symm
    · exact held
    intro r inside
    refine (gone3 r inside).2.apart held fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (cross2 a (subset a within) _ (.tail _ (.head _))).symm
    obtain ⟨y, one, rfl⟩ := List.mem_map.mp mem
    have gap : ¬y ∈ t'.list := by
      rw [order']
      intro among
      rw [order, List.append_assoc] at map2nodup
      have ⟨_, back, clear⟩ := List.nodup_append.mp map2nodup
      rcases List.mem_append.mp among with among | among
      · exact clear y among y (List.mem_append_left _ one) rfl
      · exact (List.nodup_append.mp back).2.2 y one y among rfl
    have different : (y, 48) ≠ a := by
      intro is
      rcases List.mem_cons.mp within with rfl | within
      · have sizes : (48 : Nat) = 40 := congrArg Prod.snd is
        omega
      obtain ⟨z, among, rfl⟩ := List.mem_map.mp within
      have node : y = z := congrArg Prod.fst is
      exact gap (node ▸ among)
    have turns : Std.Symm (Apart : Word × Nat → Word × Nat → Prop) := ⟨fun _ _ gap => gap.symm⟩
    exact map2.apart.forall (ynodes y one) (subset a within) different
  have count4 : readLE fin3 (K.chainman + 2600#64 + 32#64) 8 =
      BitVec.ofNat 64 t'.list.length := by
    rw [number3, length, BitVec.ofNat_add, BitVec.add_sub_cancel]
  -- The footprint up to here.
  have listedParts (b : Word × Nat)
      (mem : b ∈ pairParts (K.chainman + 2600#64) t.list ++
        (dequeParts (u2 + 184#64) s).tail) :
      b ∈ receivedParts (u2 - 4272#64, 4672) K V
        (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ mem)))
  have start : Since H [] (receivedParts (u2 - 4272#64, 4672) K V
      (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail)) 0 m
      fin := step.parts (List.forall_mem_cons.mpr
    ⟨⟨(x, 152), by simp [receivedParts, known], .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.head _)), .refl⟩⟩)
  have total2 : Since H [] (receivedParts (u2 - 4272#64, 4672) K V
      (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail))
      (0 + (c + 1)) m fin2 := by
    refine start.also step3 fun q mem => ?_
    rcases listed q mem with part | rfl | mem
    · exact .of_part (.head _) part
    · exact .of_part (.tail _ (.head _)) .refl
    · exact .of_part (by rw [state1] at mem; simp [receivedParts, mem]) .refl
  have total3 : Since H gone (receivedParts (u2 - 4272#64, 4672) K V
      (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail))
      (0 + (c + 1) + t.list.length * c) m fin3 :=
    total2.also step4 fun q mem => (writes4 q mem).elim (fun part => .of_part (.head _) part)
      fun within => .of_part (listedParts q within) .refl
  have early (b : Word × Nat)
      (new : Anew H (pairParts (K.chainman + 2600#64) t.list ++
        (dequeParts (u2 + 184#64) s).tail) fin2 b) :
      Anew H (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s).tail) m
        b :=
    Anew.later total2 new (fun r mem => .of_part mem .refl) (by simp)
  have freedAll : ∀ r ∈ gone, 0 < r.2 ∧ Anew H (pairParts (K.chainman + 2600#64) t.list ++
      (dequeParts (u2 + 184#64) s).tail) m r :=
    fun r mem => ⟨positive r mem, early r (freed r mem)⟩
  have each : ∀ a ∈ pairParts (K.chainman + 2600#64) t'.list ++
      (dequeParts (u2 + 184#64) s').tail, Anew H (pairParts (K.chainman + 2600#64) t.list ++
        (dequeParts (u2 + 184#64) s).tail) m a :=
    fun a mem => (parts4 a mem).elim (fun old' => .of_part old' .refl) (early a)
  -- The end of the iteration.
  have regs3 : ∀ i ∈ [3, 4, 19, 20, 21, 22, 23, 24, 25, 27], v3 i = u i := fun i mem =>
    (kept4 i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega)).trans (regs i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega))
  have v32 : v3 2 = u2 := (kept4 2 (by decide)).trans w2'
  have far3 : ∀ r ∈ (dequeParts (u2 + 184#64) s').tail, Apart (u2 - 4160#64, 4560) r :=
    fun r mem => ((around3.aside r (List.mem_append_right _ mem) _ (.head _)).mono_right
      (by region : Part (u2 - 4160#64, 4560) (u2 - 4272#64, 4672))).symm
  have taken3 : H.Owned fin3 (u2 - 4160#64) 4560 :=
    used_part (here4.used _ (.head _)) (by region : Part (u2 - 4160#64, 4560) (u2 - 4272#64, 4672))
  have frame4 (a : Word) (l : Nat) (part : Part (a, l) (u2 - 4272#64, 4672))
      (low : Apart (u2 - 4096#64, 4096) (a, l)) (object : Apart (u2 + 184#64, 80) (a, l))
      (low' : Apart (u2 + 128#64, 16) (a, l)) : Copy fin2 fin3 a a l := by
    have off (x : Word × Nat) (mem : x ∈ pairParts (K.chainman + 2600#64) t.list ++
        (dequeParts (u2 + 184#64) s).tail) : Apart x (a, l) :=
      (around2.aside x mem _ (.head _)).mono_right part
    refine fun _ lt => step4.keeps.byte (used_part (here3.used _ (.head _)) part)
      (fun q mem => Apart.reads (a := q.1) (n := q.2) (r := (a, l)) ?_) lt
    rcases List.mem_append.mp mem with mem | mem
    · exact (freed q mem).apart (used_part (here3.used _ (.head _)) part) off
    rcases List.mem_cons.mp mem with rfl | mem
    · exact low'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact low
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact object
      · exact off q (List.mem_append_right _ mem)
    · exact off q (List.mem_append_left _ mem)
  have saved3 : Copy m fin3 (u2 + 296#64) (u2 + 296#64) 104 := by
    have part : Part (u2 + 296#64, 104) (u2 - 4272#64, 4672) := by region
    have frame1 : Copy m fin (u2 + 296#64) (u2 + 296#64) 104 :=
      step.copy (used_part (here.used _ spart) part) fun q mem =>
        (writes1 q mem).1.mono_right part
    exact copy_trans (frame4 _ _ part (by region) (by region) (by region))
      (copy_trans (frame3 _ _ part (by region) (by region)) frame1)
  have entries : ∀ y ∈ K.known, Copy m fin3 (y + 28#64) (y + 28#64) 52 := by
    intro y mem
    have part : (28#64 : Word).toNat + 52 ≤ 152 := by decide
    have two := copy_slice (o := 28) (k := 52) (entries3 y (known1.symm ▸ mem)) part
    have three := copy_slice (o := 28) (k := 52) (entries4 y (known1.symm ▸ mem)) part
    exact copy_trans three (copy_trans two (entries1 y mem))
  have bumped : ((BitVec.ofNat 64 n).setWidth 32 + 1#32).setWidth 64 =
      BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have counted3 : readLE fin3 (K.chainman + 3220#64) 4 = BitVec.ofNat 64 (n + 1) := by
    have two := read_copied (chainman1 ▸ counter3 :
      Copy fin fin2 (K.chainman + 3220#64) (K.chainman + 3220#64) 4)
    have three := read_copied (chainman1 ▸ counter4 :
      Copy fin2 fin3 (K.chainman + 3220#64) (K.chainman + 3220#64) 4)
    exact three.trans (two.trans (counted'.trans bumped))
  have frozen3' : Frozen p m fin3 := both.trans frozen4
  have cost : 0 + (c + 1) + t.list.length * c + 0 ≤
      (1 + q.length + t.list.length) * (c + 1 + t0 * c) := by
    rw [split]
    omega
  refine leads_receivedEnd (K := K1) (q := q ++ ys.map val) (s := s') calls1
    (host.frozen frozen3') (code.frozen frozen3')
    (by rw [v32]; exact (by region : Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
    (by rw [v32]; exact taken3) (by rw [v32]; exact queue3) (by rw [v32]; exact far3) v18
    (by rw [v32]; exact (regs3 23 (by decide)).trans u23)
    (fun none v4 fin4 step5 frozen5 kept5 => ?done)
    (fun x' q' cons v4 fin4 stores stored frozen5 v9 v10 v15 kept5 => ?more)
  case done =>
    rw [v32] at step5
    obtain ⟨qnil, mapped⟩ := List.append_eq_nil_iff.mp none
    have ynil : ys = [] := List.map_eq_nil_iff.mp mapped
    have D : drain (t.list.map fun a => (key a, val a)) (x :: q) = [x] := by
      rw [drain_cons, waiting, qnil, ynil]
      simp [drain]
    have left : stuck (t.list.map fun a => (key a, val a)) (x :: q) =
        t'.list.map fun a => (key a, val a) := by
      rw [stuck_cons, waiting, rest, qnil, ynil]
      simp [stuck]
    have positive5 : ∀ b ∈ (dequeParts (u2 + 184#64) s').tail, 0 < b.2 := by
      intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · have := queue3.fits
        have := queue3.count
        change 0 < 8 * s'.size
        omega
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem
        exact Nat.le_of_ble_eq_true rfl
    have freed5 : ∀ r ∈ (dequeParts (u2 + 184#64) s').tail,
        Anew H (pairParts (K.chainman + 2600#64) t'.list ++
          (dequeParts (u2 + 184#64) s').tail) fin3 r :=
      fun r mem => .of_part (List.mem_append_right _ mem) .refl
    have low : Part (u2 - 4096#64, 4096) (u2 - 4272#64, 4672) := by region
    have writes5 : ∀ q ∈ [(u2 - 4096#64, 4096)],
        Part q (u2 - 4272#64, 4672) ∨ q ∈ pairParts (K.chainman + 2600#64) t'.list ++
          (dequeParts (u2 + 184#64) s').tail ∨ q = (mainLock, 40) ∨
            q ∈ setParts (K1.state + 160#64) W.tips.list :=
      List.forall_mem_singleton.mpr (.inl low)
    have ⟨entries5, _, counter5⟩ := around3.kept here4 step5 freed5 writes5
    have here5 : SelectionAt p H (u2 - 4272#64, 4672) K1 W fin4 :=
      here4.across step5 positive5 (fun b mem r own' =>
        around3.aside b (List.mem_append_right _ mem) r own')
        (List.forall_mem_singleton.mpr (.inl low))
    have map4 := map3.since step5 positive5 fun q mem b within => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (cross4 b within q mem).symm
      obtain rfl := List.mem_singleton.mp mem
      exact ((around3.aside b (List.mem_append_left _ within) _ (.head _)).mono_right low).symm
    have count5 : readLE fin4 (K.chainman + 2600#64 + 32#64) 8 =
        BitVec.ofNat 64 t'.list.length := by
      have object : Copy fin3 fin4 (K.chainman + 2600#64) (K.chainman + 2600#64) 40 := by
        refine fun _ lt => step5.keeps.byte map3.taken
          (fun q mem => Apart.reads (a := q.1) (n := q.2)
            (r := (K.chainman + 2600#64, 40)) ?_) lt
        rcases List.mem_append.mp mem with mem | mem
        · exact (cross4 _ (.head _) q mem).symm
        obtain rfl := List.mem_singleton.mp mem
        exact ((around3.aside _ (List.mem_append_left _ (.head _)) _
          (.head _)).mono_right low).symm
      exact (read_copied (copy_slice (o := 32) (k := 8) object (by decide))).trans count4
    have saved5 : Copy fin3 fin4 (u2 + 296#64) (u2 + 296#64) 104 := by
      have part : Part (u2 + 296#64, 104) (u2 - 4272#64, 4672) := by region
      refine fun _ lt => step5.keeps.byte (used_part (here4.used _ (.head _)) part)
        (fun q mem => Apart.reads (a := q.1) (n := q.2) (r := (u2 + 296#64, 104)) ?_) lt
      rcases List.mem_append.mp mem with mem | mem
      · exact (around3.aside q (List.mem_append_right _ mem) _ (.head _)).mono_right part
      obtain rfl := List.mem_singleton.mp mem
      change Apart (u2 - 4096#64, 4096) (u2 + 296#64, 104)
      region
    have total4 := total3.also step5 (List.forall_mem_singleton.mpr (.of_part (.head _) low))
    refine next v4 fin4 W t' (gone ++ (dequeParts (u2 + 184#64) s').tail) ?_ view ?_ ?_ ?_ ?_ ?_
      (total4.less cost) ?_ ?_ (copy_trans saved5 saved3) (frozen3'.trans frozen5)
      ((kept5 2 (by decide)).trans v32) (fun i mem => ?_)
    · rw [D]
      change SelectionAt p H (u2 - 4272#64, 4672) (K.numbers
        (Function.update K.tree.txs x (countAt own K.tree.prev K.tree.txs x))
        (Function.update K.tree.ranks.turn x n)) W fin4
      rw [← hK1]
      exact here5
    · intro y
      rw [D, tipsNow y, List.mem_singleton]
      change y ∈ V.tips.list.map V.key ∨ y = x ∧ ¬Behind K1 V x ↔
        y ∈ V.tips.list.map V.key ∨ y = x ∧ ¬Behind (K.numbers
          (Function.update K.tree.txs x (countAt own K.tree.prev K.tree.txs x))
          (Function.update K.tree.ranks.turn x n)) V y
      rw [← hK1]
      exact or_congr_right (and_congr_right fun is => by rw [is])
    · exact map4
    · exact left.symm
    · exact count5
    · rw [D]
      exact (read_copied (chainman1 ▸ counter5 :
        Copy fin3 fin4 (K.chainman + 3220#64) (K.chainman + 3220#64) 4)).trans counted3
    · intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact freedAll r mem
      · exact ⟨positive5 r mem, each r (List.mem_append_right _ mem)⟩
    · intro y mem
      exact copy_trans (copy_slice (o := 28) (k := 52) (entries5 y (known1.symm ▸ mem))
        (by decide)) (entries y mem)
    · exact (kept5 i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega)).trans (regs3 i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega))
  case more =>
    rw [v32] at stores stored
    have perm : (x' :: (q' ++ t'.list.map val)).Perm (q ++ t.list.map val) := by
      rw [← List.cons_append, ← cons, order', order, List.append_assoc]
      refine List.Perm.append_left q ?_
      simp only [List.map_append, List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    have nodup := List.nodup_cons.mp state.nodup
    have left (y : Word) (mem : y ∈ x' :: (q' ++ t'.list.map val)) :
        y ∈ q ++ t.list.map val ∧ y ≠ x :=
      ⟨perm.mem_iff.mp mem, fun is => nodup.1 (is ▸ perm.mem_iff.mp mem)⟩
    have ⟨among', other⟩ := left x' (.head _)
    have known' : x' ∈ K.known := (state.blocks x' (.tail _ among')).1
    have word : Part (u2 + 48#64, 8) (u2 - 4272#64, 4672) := by region
    have step5 : Since H [] [(u2 + 48#64, 8)] 0 fin3 fin4 :=
      .changes stores (List.forall_mem_singleton.mpr (used_part (here4.used _ (.head _)) word))
    have xentry' : (x', 152) ∈ selectionParts (u2 - 4272#64, 4672) K1 W := by
      simp [selectionParts, known1.symm ▸ known']
    have here5 : SelectionAt p H (u2 - 4272#64, 4672) K1 W fin4 :=
      here4.quiet step5 (List.forall_mem_singleton.mpr word)
    have v42 : v4 2 = u2 := (kept5 2 (by decide)).trans v32
    have queue4 : DequeAt p H (u2 + 184#64) s' (x' :: q') fin4 := by
      refine cons ▸ queue3.since step5 (by simp) fun q mem b within => ?_
      obtain rfl := List.mem_singleton.mp mem
      exact deque_apart (W := (u2 + 48#64, 8)) (Q := (u2 + 48#64, 8)) (d := u2 + 184#64)
        (s := s') (fun r inside => ((around3.aside r (List.mem_append_right _ inside) _
          (.head _)).mono_right word).symm) .refl (by region) b within
    have entryOff : Apart (u2 - 4272#64, 4672) (x', 152) := by
      obtain ⟨_, _, _, _, _, s6'⟩ := here5.below
      exact s6' x' (known1.symm ▸ known')
    have part80 : Part (x' + 80#64, 8) (x', 152) :=
      .at_ (s := (x', 152)) 80#64 8 (Nat.le_of_ble_eq_true rfl)
    have old' := here5.entries x' (known1.symm ▸ known')
    have shown' : Shown p.readable 8 (x' + 80#64, 8) := by
      have := old'.shown
      region
    refine leads_receivedPop (H := H) (s := s') (x := x') (rest := q')
      (txs := K1.tree.txs x') cover.heaps (host.frozen (frozen3'.trans frozen5))
      (code.frozen (frozen3'.trans frozen5))
      (by rw [v42]; exact (by region : Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
      (by rw [v42]; exact step5.owned taken3) (by rw [v42]; exact queue4)
      (by rw [v42]; exact far3) (.inr rfl) v9 v10 v15 shown' old'.txs
      (by rw [v42]; exact (entryOff.mono (by region : Part (u2 - 4160#64, 4560)
        (u2 - 4272#64, 4672))).mono_right part80)
      (used_part (here5.used _ xentry') part80)
      (by rw [v42]; exact fun r mem => (around3.aside r (List.mem_append_right _ mem) _
        xentry').mono_right part80)
      fun v5 fin5 s'' gone5 queue5 table size' parts5 released step6 frozen6 v13 kept6 => ?_
    rw [v42] at queue5 parts5 step6
    have chunk : (s'.chunk 0, 512) ∈ (dequeParts (u2 + 184#64) s').tail := by
      have count' := queue4.count
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun c => (c, 512))
        (chunk_mem (by omega)))
    have low : Part (u2 - 4096#64, 4096) (u2 - 4272#64, 4672) := by region
    have front : Part (u2 + 200#64, 32) (u2 - 4272#64, 4672) := by region
    have step56 : Since H gone5 [(u2 + 48#64, 8), (u2 - 4096#64, 4096), (u2 + 200#64, 32)]
        (0 + 0) fin3 fin5 :=
      (step5.parts (T := [(u2 + 48#64, 8), (u2 - 4096#64, 4096), (u2 + 200#64, 32)])
        (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).also step6
        (List.forall_mem_cons.mpr ⟨.of_part (.tail _ (.head _)) .refl,
          List.forall_mem_singleton.mpr (.of_part (.tail _ (.tail _ (.head _))) .refl)⟩)
    have positive5 : ∀ b ∈ gone5, 0 < b.2 := fun b mem => by
      rw [released b mem]
      exact Nat.le_of_ble_eq_true rfl
    have freed5 : ∀ r ∈ gone5, Anew H (pairParts (K.chainman + 2600#64) t'.list ++
        (dequeParts (u2 + 184#64) s').tail) fin3 r := fun r mem =>
      .of_part (List.mem_append_right _ (released r mem ▸ chunk)) .refl
    have inStack : ∀ q ∈ [(u2 + 48#64, 8), (u2 - 4096#64, 4096), (u2 + 200#64, 32)],
        Part q (u2 - 4272#64, 4672) :=
      List.forall_mem_cons.mpr ⟨word, List.forall_mem_cons.mpr
        ⟨low, List.forall_mem_singleton.mpr front⟩⟩
    have writes5 : ∀ q ∈ [(u2 + 48#64, 8), (u2 - 4096#64, 4096), (u2 + 200#64, 32)],
        Part q (u2 - 4272#64, 4672) ∨ q ∈ pairParts (K.chainman + 2600#64) t'.list ++
          (dequeParts (u2 + 184#64) s').tail ∨ q = (mainLock, 40) ∨
            q ∈ setParts (K1.state + 160#64) W.tips.list :=
      fun q mem => .inl (inStack q mem)
    have ⟨entries5, pointer5, counter5⟩ := around3.kept here4 step56 freed5 writes5
    have still5 {a : Word} {l : Nat} (held : H.Owned fin3 a l)
        (gap : ∀ x ∈ pairParts (K.chainman + 2600#64) t'.list ++
          (dequeParts (u2 + 184#64) s').tail, Apart x (a, l)) : H.Owned fin5 a l :=
      fun i lt => step56.used _ (held i lt) (outside_iff.mpr fun r mem hit =>
        (freed5 r mem).apart held gap _ hit (hits_offset lt))
    have here6 : SelectionAt p H (u2 - 4272#64, 4672) K1 W fin5 :=
      here4.across step56 positive5 (fun b mem r own' =>
        (freed5 b mem).apart (here4.used r own') fun a within =>
          around3.aside a within r own') fun q mem => .inl (inStack q mem)
    have kept56 (a : Word) (l : Nat) (part : Part (a, l) (u2 - 4272#64, 4672))
        (one : Apart (u2 + 48#64, 8) (a, l)) (two : Apart (u2 - 4096#64, 4096) (a, l))
        (three : Apart (u2 + 200#64, 32) (a, l)) : Copy fin3 fin5 a a l := by
      refine fun _ lt => step56.keeps.byte (used_part (here4.used _ (.head _)) part)
        (fun q mem => Apart.reads (a := q.1) (n := q.2) (r := (a, l)) ?_) lt
      rcases List.mem_append.mp mem with mem | mem
      · exact (freed5 q mem).apart (used_part (here4.used _ (.head _)) part) fun x within =>
          (around3.aside x within _ (.head _)).mono_right part
      rcases List.mem_cons.mp mem with rfl | mem
      · exact one
      rcases List.mem_cons.mp mem with rfl | mem
      · exact two
      obtain rfl := List.mem_singleton.mp mem
      exact three
    have mapAway : ∀ q ∈ gone5 ++ [(u2 + 48#64, 8), (u2 - 4096#64, 4096), (u2 + 200#64, 32)],
        ∀ b ∈ pairParts (K.chainman + 2600#64) t'.list, Apart q b := by
      intro q mem b within
      rcases List.mem_append.mp mem with mem | mem
      · rw [released q mem]
        exact (cross4 b within _ chunk).symm
      exact ((around3.aside b (List.mem_append_left _ within) _ (.head _)).mono_right
        (inStack q mem)).symm
    have map5 := map3.since step56 positive5 mapAway
    have sub5 : ∀ r ∈ (dequeParts (u2 + 184#64) s'').tail,
        r ∈ (dequeParts (u2 + 184#64) s').tail := fun r mem =>
      (queue5.tail_from (P := fun _ => False) (fun r mem => .inl (parts5 r mem))
        r mem).resolve_right id
    have subParts : ∀ a ∈ pairParts (K.chainman + 2600#64) t'.list ++
        (dequeParts (u2 + 184#64) s'').tail,
        a ∈ pairParts (K.chainman + 2600#64) t'.list ++
          (dequeParts (u2 + 184#64) s').tail := fun a mem =>
      (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
        List.mem_append_right _ (sub5 a mem)
    have held5 : ∀ a ∈ pairParts (K.chainman + 2600#64) t'.list ++
        (dequeParts (u2 + 184#64) s'').tail, H.Owned fin5 a.1 a.2 := by
      intro a mem
      rcases List.mem_append.mp mem with mem | mem
      · exact map5.used a mem
      · exact queue5.used a (List.mem_of_mem_tail mem)
    have around5 : ReceivedSite p lib H f g (u2 - 4272#64, 4672) K1 W
        (pairParts (K.chainman + 2600#64) t'.list ++ (dequeParts (u2 + 184#64) s'').tail) fin5 :=
      around3.across here4 step56 (frozen5.trans frozen6) freed5 writes5
        (still5 around3.site.taken fun a mem => (around3.clear a mem).2.2)
        (still5 around3.pointer fun a mem => (around3.clear a mem).1)
        (still5 around3.counter fun a mem => (around3.clear a mem).2.1) rfl rfl
        (fun b mem => .inl mem) (fun a mem => .inl (subParts a mem)) held5 (.inl fun b mem => mem)
    have count5 : readLE fin5 (K.chainman + 2600#64 + 32#64) 8 =
        BitVec.ofNat 64 t'.list.length := by
      have object : Copy fin3 fin5 (K.chainman + 2600#64) (K.chainman + 2600#64) 40 :=
        fun _ lt => step56.keeps.byte map3.taken
          (fun q mem => (mapAway q mem _ (.head _)).reads) lt
      exact (read_copied (copy_slice (o := 32) (k := 8) object (by decide))).trans count4
    have block5 : readLE fin5 (u2 + 48#64) 8 = x' := by
      have : Copy fin4 fin5 (u2 + 48#64) (u2 + 48#64) 8 := by
        refine fun _ lt => step6.keeps.byte (used_part (here5.used _ (.head _)) word)
          (fun q mem => Apart.reads (a := q.1) (n := q.2) (r := (u2 + 48#64, 8)) ?_) lt
        rcases List.mem_append.mp mem with mem | mem
        · rw [released q mem]
          exact (around3.aside _ (List.mem_append_right _ chunk) _ (.head _)).mono_right word
        rcases List.mem_cons.mp mem with rfl | mem
        · change Apart (u2 - 4096#64, 4096) (u2 + 48#64, 8)
          region
        obtain rfl := List.mem_singleton.mp mem
        change Apart (u2 + 200#64, 32) (u2 + 48#64, 8)
        region
      exact (read_copied this).trans stored
    have counted5 : readLE fin5 (K.chainman + 3220#64) 4 = BitVec.ofNat 64 (n + 1) :=
      (read_copied (chainman1 ▸ counter5 :
        Copy fin3 fin5 (K.chainman + 3220#64) (K.chainman + 3220#64) 4)).trans counted3
    have saved5 : Copy m fin5 (u2 + 296#64) (u2 + 296#64) 104 := by
      have part : Part (u2 + 296#64, 104) (u2 - 4272#64, 4672) := by region
      exact copy_trans (kept56 _ _ part (by region) (by region) (by region)) saved3
    have entries6 : ∀ y ∈ K.known, Copy m fin5 (y + 28#64) (y + 28#64) 52 := fun y mem =>
      copy_trans (copy_slice (o := 28) (k := 52) (entries5 y (known1.symm ▸ mem)) (by decide))
        (entries y mem)
    have total5 := total3.also step56 fun q mem => .of_part (.head _) (inStack q mem)
    have lengths : q'.length + 1 = q.length + ys.length := by
      have := congrArg List.length cons
      simpa using this.symm
    have more' : q'.length + t'.list.length + 1 = q.length + t.list.length := by omega
    have others (y : Word) (mem : y ∈ q' ++ t'.list.map val) :
        y ∈ q ++ t.list.map val ∧ y ≠ x := left y (.tail _ mem)
    have zero (y : Word) (mem : y ∈ x' :: (q' ++ t'.list.map val)) : K1.tree.txs y = 0#64 := by
      have ⟨among, ne⟩ := left y mem
      rw [hK1]
      exact (Function.update_of_ne ne ..).trans (state.later y among)
    have state5 : ReceivedState p lib H f g u2 own key val K1 W t' s'' x' q' (n + 1) fin5 :=
      { selection := here6
        around := by rw [chainman1]; exact around5
        queue := queue5
        map := by rw [chainman1]; exact map5
        cross := by
          rw [chainman1]
          exact fun a within b mem => cross4 a within b (sub5 b mem)
        count := by rw [chainman1]; exact count5
        block := block5
        counter := by rw [chainman1]; exact counted5
        few := by omega
        short := by omega
        small := size' ▸ small'
        nodup := perm.nodup_iff.mpr nodup.2
        blocks := fun y mem => by
          have ⟨among, ne⟩ := left y mem
          have ⟨known'', out, value', write⟩ := state.blocks y (.tail _ among)
          refine ⟨known1.symm ▸ known'', fun tipped => ?_, ?_, write⟩
          · exact ((tipsNow y).mp tipped).elim out fun both => ne both.1
          · have := read_copied (copy_slice (o := 44) (k := 4) (entries6 y known'') (by decide))
            rw [BitVec.add_assoc] at this
            exact this.trans value'
        first := .inl (zero x' (.head _))
        later := fun y mem => zero y (.tail _ mem)
        prev := fun y mem some => by
          have tree : K1.tree.prev = K.tree.prev := by rw [hK1]; rfl
          rw [tree] at some ⊢
          rw [known1]
          have among : y ∈ q ++ ys.map val := cons ▸ mem
          rcases List.mem_append.mp among with among | among
          · exact state.prev y (.tail _ among) some
          obtain ⟨a, one, rfl⟩ := List.mem_map.mp among
          have node : a ∈ t.list := by
            rw [order]
            exact List.mem_append_left _ (List.mem_append_right _ one)
          rw [state.links a node, equal a one]
          exact known
        links := fun a mem => by
          have tree : K1.tree.prev = K.tree.prev := by rw [hK1]; rfl
          rw [tree]
          exact state.links a (sub.subset mem)
        tip := fun k last => by
          rw [activeSame] at last
          have ⟨known'', out⟩ := state.tip k last
          exact ⟨known1.symm ▸ known'', fun mem => out (.tail _ (left k mem).1)⟩ }
    have v52 : v5 2 = u2 := (kept6 2 (by decide)).trans v42
    have regs5 : ∀ i ∈ [3, 4, 19, 20, 21, 22, 23, 24, 25, 27], v5 i = u i := fun i mem =>
      (kept6 i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega)).trans ((kept5 i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega)).trans (regs3 i mem))
    have room' : ∃ k, H.room fin5 (k + (1 + q'.length + t'.list.length) * (c + 1 + t0 * c)) :=
      room.imp fun k all => by
        have rest' : 1 + q'.length + t'.list.length = q.length + t.list.length := by omega
        rw [rest']
        rw [split] at all
        have := total5.room (k + (q.length + t.list.length) * (c + 1 + t0 * c) +
          (t0 * c - t.list.length * c)) (by
          rwa [show k + (q.length + t.list.length) * (c + 1 + t0 * c) +
            (t0 * c - t.list.length * c) + (0 + (c + 1) + t.list.length * c + (0 + 0)) =
            k + (c + 1 + t0 * c + (q.length + t.list.length) * (c + 1 + t0 * c)) by omega])
        exact room_fewer (n := t0 * c - t.list.length * c) this
    refine ih (q'.length + t'.list.length) (by omega) K1 W t' s'' x' q' (n + 1) v5 fin5 rfl
      calls1 (by rw [chainman1]; exact live) state5
      (host.frozen (frozen3'.trans (frozen5.trans frozen6)))
      (code.frozen (frozen3'.trans (frozen5.trans frozen6))) stack room'
      (by have := sub.length_le; omega) v52 ((kept6 9 (by decide)).trans v9) v13
      (by rw [chainman1]; exact (regs5 19 (by decide)).trans u19)
      (by rw [chainman1]; exact (regs5 20 (by decide)).trans u20)
      (by rw [chainman1]; exact (regs5 21 (by decide)).trans u21)
      (by rw [chainman1]; exact (regs5 22 (by decide)).trans u22)
      ((regs5 23 (by decide)).trans u23) ((regs5 24 (by decide)).trans u24)
      fun v6 fin6 W' t'' gone6 sel6 view6 tips6 map6 stuck6 count6 counter6 since6 freed6
        entries7 saved6 frozen7 v62 kept7 => ?_
    have D : drain (t.list.map fun a => (key a, val a)) (x :: q) =
        x :: drain (t'.list.map fun a => (key a, val a)) (x' :: q') := by
      rw [drain_cons, waiting, rest, cons]
    have S : stuck (t.list.map fun a => (key a, val a)) (x :: q) =
        stuck (t'.list.map fun a => (key a, val a)) (x' :: q') := by
      rw [stuck_cons, waiting, rest, cons]
    have inside' : ∀ y ∈ drain (t'.list.map fun a => (key a, val a)) (x' :: q'),
        y ∈ x' :: (q' ++ t'.list.map val) := by
      intro y mem
      rcases drain_mem _ _ y mem with mem | mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        · exact .tail _ (List.mem_append_left _ mem)
      · rw [List.map_map] at mem
        exact .tail _ (List.mem_append_right _ mem)
    have numbers : K1.numbers (counted own K1.tree.prev K1.tree.txs
          (drain (t'.list.map fun a => (key a, val a)) (x' :: q')))
        (numbered K1.tree.ranks.turn (n + 1)
          (drain (t'.list.map fun a => (key a, val a)) (x' :: q'))) =
        K.numbers (counted own K.tree.prev K.tree.txs
          (drain (t.list.map fun a => (key a, val a)) (x :: q)))
        (numbered K.tree.ranks.turn n
          (drain (t.list.map fun a => (key a, val a)) (x :: q))) := by
      rw [D, hK1]
      rfl
    have stable (y : Word) (out : y ∉ drain (t'.list.map fun a => (key a, val a)) (x' :: q')) :
        numbered K1.tree.ranks.turn (n + 1)
          (drain (t'.list.map fun a => (key a, val a)) (x' :: q')) y = K1.tree.ranks.turn y :=
      numbered_apart out
    have xout : x ∉ drain (t'.list.map fun a => (key a, val a)) (x' :: q') := fun mem =>
      (left x (inside' x mem)).2 rfl
    have behind : Behind (K.numbers (counted own K.tree.prev K.tree.txs
          (drain (t.list.map fun a => (key a, val a)) (x :: q)))
        (numbered K.tree.ranks.turn n
          (drain (t.list.map fun a => (key a, val a)) (x :: q)))) V x ↔ Behind K1 V x := by
      rw [← numbers]
      refine exists_congr fun k => and_congr_right fun last => ?_
      have kout : k ∉ drain (t'.list.map fun a => (key a, val a)) (x' :: q') := fun mem =>
        (state.tip k last).2 (.tail _ (left k (inside' k mem)).1)
      unfold Ranks.Less
      change (K1.tree.ranks.work x < K1.tree.ranks.work k ∨
          K1.tree.ranks.work x = K1.tree.ranks.work k ∧
            (numbered K1.tree.ranks.turn (n + 1) (drain (t'.list.map fun a => (key a, val a))
                (x' :: q')) k <
              numbered K1.tree.ranks.turn (n + 1) (drain (t'.list.map fun a => (key a, val a))
                (x' :: q')) x ∨
            numbered K1.tree.ranks.turn (n + 1) (drain (t'.list.map fun a => (key a, val a))
                (x' :: q')) x =
              numbered K1.tree.ranks.turn (n + 1) (drain (t'.list.map fun a => (key a, val a))
                (x' :: q')) k ∧ k.toNat < x.toNat)) ↔ _
      rw [stable x xout, stable k kout]
    have total6 := total5.also since6 (by
      have later (b : Word × Nat) (unused : Unused H fin b) :
          Anew H (receivedParts (u2 - 4272#64, 4672) K V
            (pairParts (K.chainman + 2600#64) t.list ++
              (dequeParts (u2 + 184#64) s).tail)) m b :=
        Anew.later start (.of_unused (G := []) unused) (by simp) (by simp)
      have wide (b : Word × Nat)
          (new : Anew H (pairParts (K.chainman + 2600#64) t.list ++
            (dequeParts (u2 + 184#64) s).tail) m b) :
          Anew H (receivedParts (u2 - 4272#64, 4672) K V
            (pairParts (K.chainman + 2600#64) t.list ++
              (dequeParts (u2 + 184#64) s).tail)) m b :=
        Anew.later (Since.refl (S := [])) new
          (fun r mem => .of_part (listedParts r mem) .refl) (by simp)
      intro b mem
      simp only [receivedParts, List.mem_cons, List.mem_append] at mem
      rcases mem with rfl | rfl | rfl | ((mem | mem) | mem) | mem
      · exact .of_part (.head _) .refl
      · exact .of_part (.tail _ (.head _)) .refl
      · exact .of_part (.tail _ (.tail _ (.head _))) (by rw [chainman1]; exact .refl)
      · rw [known1] at mem
        obtain ⟨y, among, rfl⟩ := List.mem_map.mp mem
        exact .of_part (r := (y, 152)) (by simp [receivedParts, among]) .refl
      · rcases newTips b mem with old'' | unused
        · exact .of_part (by rw [state1] at old''; simp [receivedParts, old'']) .refl
        · exact later b unused
      · rw [changedSame, manager1] at mem
        exact .of_part (by simp [receivedParts, mem]) .refl
      · refine wide b (each b (subParts b ?_))
        rw [chainman1] at mem
        exact List.mem_append.mpr mem)
    have freedLate : ∀ r ∈ gone ++ gone5 ++ gone6, 0 < r.2 ∧
        Anew H (pairParts (K.chainman + 2600#64) t.list ++
          (dequeParts (u2 + 184#64) s).tail) m r := by
      have before : ∀ r ∈ gone ++ gone5, 0 < r.2 ∧
          Anew H (pairParts (K.chainman + 2600#64) t.list ++
            (dequeParts (u2 + 184#64) s).tail) m r := by
        intro r mem
        rcases List.mem_append.mp mem with mem | mem
        · exact freedAll r mem
        refine ⟨positive5 r mem, each r (List.mem_append_right _ ?_)⟩
        rw [released r mem]
        exact chunk
      intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact before r mem
      refine ⟨(freed6 r mem).1, Anew.later total5 (freed6 r mem).2 (fun a among => ?_)
        fun a among => (before a among).2⟩
      rw [chainman1] at among
      exact each a (subParts a among)
    have cost' : 0 + (c + 1) + t.list.length * c + (0 + 0) +
        (1 + q'.length + t'.list.length) * (c + 1 + t0 * c) ≤
          (1 + q.length + t.list.length) * (c + 1 + t0 * c) := by
      rw [show 1 + q'.length + t'.list.length = q.length + t.list.length by omega, split]
      omega
    refine next v6 fin6 W' t'' (gone ++ gone5 ++ gone6) (by rw [← numbers]; exact sel6)
      (view6.trans (by rw [view])) (fun y => ?_) (by rw [chainman1] at map6; exact map6)
      (by rw [S]; exact stuck6) (by rw [chainman1] at count6; exact count6) ?_
      (total6.less cost') freedLate (fun y mem => ?_) (copy_trans saved6 saved5)
      (frozen3'.trans (frozen5.trans (frozen6.trans frozen7))) v62 fun i mem => ?_
    · have now := tips6 y
      rw [numbers] at now
      have same : Behind (K.numbers (counted own K.tree.prev K.tree.txs
            (drain (t.list.map fun a => (key a, val a)) (x :: q)))
          (numbered K.tree.ranks.turn n
            (drain (t.list.map fun a => (key a, val a)) (x :: q)))) W y ↔
          Behind (K.numbers (counted own K.tree.prev K.tree.txs
            (drain (t.list.map fun a => (key a, val a)) (x :: q)))
          (numbered K.tree.ranks.turn n
            (drain (t.list.map fun a => (key a, val a)) (x :: q)))) V y := by
        unfold Behind
        rw [activeSame]
      rw [same] at now
      rw [now, tipsNow y]
      conv_rhs => arg 2; arg 1; rw [D, List.mem_cons]
      constructor
      · rintro ((one | ⟨is, ahead⟩) | ⟨one, ahead⟩)
        · exact .inl one
        · exact .inr ⟨.inl is, fun back => ahead (behind.mp (is ▸ back))⟩
        · exact .inr ⟨.inr one, ahead⟩
      · rintro (one | ⟨is | one, ahead⟩)
        · exact .inl (.inl one)
        · exact .inl (.inr ⟨is, fun back => ahead (is ▸ behind.mpr back)⟩)
        · exact .inr ⟨one, ahead⟩
    · rw [chainman1] at counter6
      rw [counter6, D, List.length_cons]
      congr 1
      omega
    · exact copy_trans (entries7 y (known1.symm ▸ mem)) (entries6 y mem)
    · exact (kept7 i mem).trans (regs5 i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega))

end BtcLean.Impl.ISA.RV64.Chain
