import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveSite
import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveState
import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.RV64.Chain.Active.AddedTip
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionSteps

/-!
  # A new candidate for the best chain in Core on RV64

  When the node has a new block with all its ancestors, `TryAddBlockIndexCandidate` adds the block
  to the set of candidates, unless the block comes before the tip of the active chain.

  Checked claims:
  * `leads_tryAddTip`: the function adds the entry exactly in this case. The theorem is for the
    active `Chainstate`. Core has a second one only while it checks a snapshot.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {S : Word × Nat}
  {cell e k y b : Word} {K : ChainPlace} {V : ChainView} {r u : Nat → Word} {m heap fin : Memory}
  {xs ys : List Word}

/-- What the function may change. -/
abbrev tryParts (K : ChainPlace) (V : ChainView) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4272#64, 4272) :: (mainLock, 40) :: setParts (K.state + 160#64) V.tips.list

/-- The entry `e` comes before the tip of the active chain. -/
def Behind (K : ChainPlace) (V : ChainView) (e : Word) : Prop :=
  ∃ k, V.active.getLast? = some k ∧ K.tree.ranks.Less e k

/-- The state after the function. -/
def Tried (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (K : ChainPlace) (V : ChainView)
    (e : Word) (r : Nat → Word) (m fin : Memory) : Prop :=
  ∃ W, SelectionAt p H S K W fin ∧ Since H [] (tryParts K V r) 1 m fin ∧
    (Behind K V e ∧ W = V ∨ ¬Behind K V e ∧ WithTip H V e m W)

/-- The end of the function. -/
private abbrev TryEnd (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (K : ChainPlace)
    (V : ChainView) (e : Word) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64TryAddTipBase, r, m⟩ (tryParts K V r) fun _ fin => Tried p H S K V e r m fin

/-- The saved registers. -/
private def TrySaved (p : Permissions) (lib : Library) (cell e : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧ readLE heap (r 2 - 120#64) 8 = e ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = readLE heap cell 8

/-- They survive a step that keeps the frame. -/
private theorem TrySaved.copied (saved : TrySaved p lib cell e r m) (same : Frozen p m heap)
    (one : Copy m heap (r 2 - 120#64) (r 2 - 120#64) 8)
    (two : Copy m heap (r 2 - 72#64) (r 2 - 72#64) 72) : TrySaved p lib cell e r heap := by
  obtain ⟨host, code, name, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The registers after the comparison with the tip. -/
private def TryRegs (cell : Word) (K : ChainPlace) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 128#64 ∧ u 8 = K.state ∧ u 9 = cell ∧ Keeps [3, 4, 23, 24, 25, 26, 27] u r

/-- The last entry of a vector is 8 bytes before its end. -/
private theorem last_place (first last : Word) :
    first + (last - first + 18446744073709551608#64) = last - 8#64 := by bv_decide

/-- An address in the frame. -/
private theorem frame_place (top : Word) : top + 18446744073709551488#64 = top - 128#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem try_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (saved : TrySaved p lib cell e r heap) (u2 : u 2 = r 2 - 128#64) (u9 : u 9 = cell)
    (kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r) (done : Tried p H S K V e r m heap) :
    Leads p lib ⟨coreRV64TryAddTipBase + 110#64, u, heap⟩ (TryEnd p H S K V e r m) := by
  obtain ⟨host, code, name, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tryAddTip
  rv_run code'
  rv_run code'
  have ⟨_, _, total, _⟩ := done
  exact handed_back link rfl (by rv_fact) (by rv_keeps) total.keeps done

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem try_node (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (part : Part (r 2 - 4272#64, 4272) S) (saved : TrySaved p lib cell e r heap)
    (here : SelectionAt p H S K V heap) (known : e ∈ K.known)
    (room : ∃ k, H.room heap (k + 1))
    (spot : TipSpot K.tree.ranks V.tips (K.state + 160#64) V.key e y b xs ys heap)
    (regs : TryRegs cell K r u) (u18 : u 18 = y) (u20 : u 20 = b) (u21 : u 21 = K.state + 160#64)
    (u22 : u 22 = e) (ends : ∀ fin, Since H []
      ((r 2 - 128#64 - 4096#64, 4096) :: setParts (K.state + 160#64) V.tips.list) 1 heap fin →
        (∃ W, WithTip H V e heap W ∧ SelectionAt p H S K W fin) → Tried p H S K V e r m fin) :
    Leads p lib ⟨coreRV64TryAddTipBase + 240#64, u, heap⟩ (TryEnd p H S K V e r m) := by
  have place : K.state + 160#64 + 32#64 = K.state + 192#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨host, code, _⟩ := saved
  obtain ⟨u2, u8, u9, kept⟩ := regs
  have keep := host.keep
  have nodes := here.tips
  have low : Part (r 2 - 128#64 - 4096#64, 4096) (r 2 - 4272#64, 4272) := by region
  have gap := fun q mem => (here.below.2.2.2.1 q mem).mono (low.trans part)
  have own := nodes.object
  have taken : H.Owned heap (r 2 - 128#64 - 4096#64) 4096 :=
    used_part (here.used S (.head _)) (low.trans part)
  have code' := code.chain .tryAddTip
  rv_run code'
  rv_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room)) with q out same1 kept1 grant
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have fresh := unused_grant grant
  have ownNode := granted_own grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have later : Later p heap out := same1
  have code' := code.chain .tryAddTip
  rv_run code'
  refine leads_pause (known := fun e2 => Changes [(a + 32#64, 8)] out e2 ∧
    readLE e2 (a + 32#64) 8 = e ∧ Host p lib cell e2 ∧ ChainCode p e2 ∧
    Later p heap e2) ⟨by region, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, value2, host, code, same⟩
  obtain ⟨movable, tree, side⟩ := tip_ready nodes gap taken grant stores spot
  rw [Side] at side
  have order := spot.1
  rv_call (leads_graft (t := V.tips) (h := K.state + 160#64) (x := a) (xs := xs) (ys := ys)
    cover.trees) with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have code' := code.chain .tryAddTip
  have number := tip_number nodes gap grant stores linked
  have count : readLE heap (K.state + 192#64) 8 = BitVec.ofNat 64 V.tips.list.length := here.count
  rw [place] at number
  rv_run code' 110
  refine leads_pause (known := fun e2 => Changes [(K.state + 160#64 + 32#64, 8)] fin e2 ∧
    Later p heap e2 ∧ readLE e2 (K.state + 192#64) 8 = BitVec.ofNat 64 (V.tips.list.length + 1))
    ⟨by region, by assumption, ?_⟩ ?_
  · rw [BitVec.ofNat_add]
    rv_fact
  rintro e2 ⟨counted, same, count1⟩
  obtain ⟨added, total⟩ := tip_joined
    (S := (r 2 - 128#64 - 4096#64, 4096) :: setParts (K.state + 160#64) V.tips.list)
    .refl nodes gap taken here.sorted spot grant stores value2 linked counted tree' order'
      (by rwa [place]) fun q mem => ⟨q, mem, .refl⟩
  obtain ⟨W, with_, state, _⟩ := here.added (low.trans part) known added
  have clear (s : Word × Nat) (within : Part s (r 2 - 4272#64, 4272))
      (off : Apart (r 2 - 128#64 - 4096#64, 4096) s) : Copy heap e2 s.1 s.1 s.2 :=
    total.copy (used_part (here.used S (.head _)) (within.trans part))
      (List.forall_mem_cons.mpr ⟨off, fun q mem =>
        ((here.below.2.2.2.1 q mem).mono (within.trans part)).symm⟩)
  exact try_exit link stack (saved.copied same (clear (r 2 - 120#64, 8) (by region) (by region))
    (clear (r 2 - 72#64, 72) (by region) (by region))) (by rv_fact) (by rv_fact) (by rv_keeps)
      (ends _ total ⟨W, with_, state⟩)

set_option maxRecDepth 65536 in
/-- The function searches the place of the entry and adds it. -/
private theorem try_place (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (part : Part (r 2 - 4272#64, 4272) S) (saved : TrySaved p lib cell e r heap)
    (here : SelectionAt p H S K V heap) (known : e ∈ K.known)
    (room : ∃ k, H.room heap (k + 1)) (regs : TryRegs cell K r u)
    (ends : ∀ fin, Since H []
      ((r 2 - 4272#64, 4272) :: setParts (K.state + 160#64) V.tips.list) 1 heap fin →
        (∃ W, WithTip H V e heap W ∧ SelectionAt p H S K W fin) → Tried p H S K V e r m fin) :
    Leads p lib ⟨coreRV64TryAddTipBase + 210#64, u, heap⟩ (TryEnd p H S K V e r m) := by
  have place : K.state + 152#64 + 8#64 = K.state + 160#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨host, code, name, _⟩ := saved
  have ⟨u2, u8, u9, kept⟩ := regs
  have keep := host.keep
  have used := here.used S (.head _)
  have clear := fun q mem => (here.below.2.2.2.1 q mem).mono part
  have low : Part (r 2 - 128#64 - 176#64, 176) (r 2 - 4272#64, 4272) := by region
  have code' := code.chain .tryAddTip
  rv_run code'
  have site := here.search (Q := (r 2 - 128#64 - 176#64, 176)) (a := r 2 - 120#64) (low.trans part)
    known (by region) name (by region)
  rw [← place] at site
  rv_call (leads_tipPlace host code (site := site) (sorted := here.sorted)) with q out changes
    placed
  rw [place] at placed
  replace saved := saved.copied (changes_frozen changes (by simpa using by region))
    (changes_copy changes (by simpa using by region)) (changes_copy changes
      (by simpa using by region))
  have code' := saved.2.1.chain .tryAddTip
  rv_run code' 110
  refine leads_pause (known := fun e2 => Changes [(r 2 - 104#64, 16)] out e2) (by region) ?_
  rintro e2 stores
  have pair : Part (r 2 - 104#64, 16) (r 2 - 4272#64, 4272) := by region
  have all : Changes [(r 2 - 4272#64, 4272)] heap e2 :=
    (changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)).trans
      (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, pair⟩))
  have copies (x : Word) (mem : x ∈ V.tips.list) : Copy out e2 x x 40 := changes_copy stores
    (List.forall_mem_singleton.mpr ((clear (x, 40) (node_part mem)).mono pair))
  replace saved := saved.copied (changes_frozen stores (by simpa using by region))
    (changes_copy stores (by simpa using by region)) (changes_copy stores
      (by simpa using by region))
  have code' := saved.2.1.chain .tryAddTip
  have first {f : Memory} (all : Changes [(r 2 - 4272#64, 4272)] heap f) :
      Since H [] [(r 2 - 4272#64, 4272)] 0 heap f ∧ SelectionAt p H S K V f := by
    have since : Since H [] [(r 2 - 4272#64, 4272)] 0 heap f := .changes all
      (List.forall_mem_singleton.mpr (used_part used part))
    exact ⟨since, here.quiet since (List.forall_mem_singleton.mpr part)⟩
  rcases placed with ⟨none, mem, same⟩ | ⟨q10, some, b, xs, ys, spot⟩
  · rw [ite_eq_left none]
    obtain ⟨since, state⟩ := first all
    refine try_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps) (ends _
      ((since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide)) ⟨V,
        ⟨_, _, rfl, .inl ⟨List.mem_map.mpr ⟨_, mem, same⟩, rfl, rfl⟩⟩, state⟩)
  · rw [ite_eq_right some]
    have ⟨order, before, after, side⟩ := spot
    replace side := side_copied side order copies
    have next (w : Nat → Word) (f : Memory) (saved : TrySaved p lib cell e r f)
        (all : Changes [(r 2 - 4272#64, 4272)] heap f)
        (side : Side V.tips (K.state + 160#64) (q 11) b xs ys f) (regs : TryRegs cell K r w)
        (w18 : w 18 = q 11) (w20 : w 20 = b) (w21 : w 21 = K.state + 160#64) (w22 : w 22 = e) :
        Leads p lib ⟨coreRV64TryAddTipBase + 240#64, w, f⟩ (TryEnd p H S K V e r m) := by
      obtain ⟨since, state⟩ := first all
      refine try_node cover link stack part saved state known (room.imp fun k all =>
        since.room (k + 1) all) ⟨order, before, after, side⟩ regs w18 w20 w21 w22
          fun fin step ⟨W, with_, last⟩ => ends fin ?_ ⟨W, with_.since since, last⟩
      refine (since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans step (by simp)
        (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, by region⟩, fun q mem =>
          .inl ⟨q, .tail _ mem, .refl⟩⟩)
    rv_run code' 240 318
    rv_run code' 240
    refine leads_branch (fun top => ?_) fun other => ?_
    · have flag : b = 1#64 := by
        rcases side with ⟨b1, _⟩ | ⟨_, last, _⟩
        · exact b1
        · have mem : K.state + 160#64 ∈ V.tips.list := by
            rw [order, top]
            exact List.mem_append_left _ (List.mem_of_getLast? last)
          exact absurd mem (List.nodup_cons.mp here.tips.nodup).1
      exact next _ _ saved all side ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
        (Eq.trans (by rv_fact) flag.symm) (by rv_fact) (by rv_fact)
    · have ⟨mem, sides⟩ : q 11 ∈ V.tips.list ∧ (b = 1#64 ∧ K.tree.ranks.Less e (V.key (q 11)) ∨
          b = 0#64 ∧ ¬K.tree.ranks.Less e (V.key (q 11))) := by
        rw [order]
        rcases side with ⟨b1, ⟨_, same⟩ | ⟨head, _⟩⟩ | ⟨b0, last, _⟩
        · exact absurd same.symm other
        · have mem := List.mem_of_mem_head? head
          exact ⟨List.mem_append_right _ mem, .inl ⟨b1, after _ mem⟩⟩
        · have mem := List.mem_of_getLast? last
          exact ⟨List.mem_append_left _ mem, .inr ⟨b0,
            K.tree.ranks.less_asymm (before _ mem)⟩⟩
      obtain ⟨_, state⟩ := first all
      have ⟨host, code, _⟩ := saved
      have own := state.tips.own _ mem
      have holds := state.tips.holds _ mem
      have small : Part (r 2 - 128#64 - 96#64, 96) (r 2 - 4272#64, 4272) := by region
      have slice (a : Word) : Part (a + 40#64, 104) (a, 152) :=
        .at_ (s := (a, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
      have far (a : Word) (mem : a ∈ K.known) : Apart (r 2 - 128#64 - 96#64, 96) (a + 40#64, 104) :=
        ((here.below.2.2.2.2.2 a mem).mono (small.trans part)).mono_right (slice a)
      have farKey := far _ (here.known _ mem)
      have farMine := far e known
      rv_run code'
      rv_call (leads_rankCompare (one := (state.entries e known).rank)
        (two := (state.entries _ (here.known _ mem)).rank)) host code.header code.uint
        with v e3 step result
      replace result : v 10 = b := by
        rcases sides with ⟨rfl, less⟩ | ⟨rfl, less⟩ <;> simpa [less, flag] using result
      have more : Changes [(r 2 - 4272#64, 4272)] e2 e3 :=
        step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, small⟩)
      replace saved := saved.copied (changes_frozen step (by simpa using by region))
        (changes_copy step (by simpa using by region)) (changes_copy step
          (by simpa using by region))
      have code' := saved.2.1.chain .tryAddTip
      have copies (x : Word) (mem : x ∈ V.tips.list) : Copy e2 e3 x x 40 :=
        changes_copy more (List.forall_mem_singleton.mpr (clear (x, 40) (node_part mem)))
      rv_run code' 240
      exact next _ _ saved (all.trans more) (side_copied side order copies)
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact)

set_option maxRecDepth 65536 in
/-- The entry does not come before the tip. The function finds that its `Chainstate` is the active
one. -/
private theorem try_state {f g : Word} (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (part : Part (r 2 - 4272#64, 4272) S) (saved : TrySaved p lib cell e r heap)
    (here : SelectionAt p H S K V heap) (site : ActiveSite p lib H f g S K V heap)
    (known : e ∈ K.known) (room : ∃ k, H.room m (k + 1)) (regs : TryRegs cell K r u)
    (ahead : ¬Behind K V e) (trail : Since H [] [(r 2 - 4272#64, 4272)] 0 m heap) :
    Leads p lib ⟨coreRV64TryAddTipBase + 68#64, u, heap⟩ (TryEnd p H S K V e r m) := by
  have ⟨host, code, _⟩ := saved
  have ⟨u2, u8, u9, kept⟩ := regs
  have keep := host.keep
  have used := here.used S (.head _)
  have fields := here.fields
  have chainman := here.chainman
  have low : Part (r 2 - 128#64 - 4144#64, 4144) (r 2 - 4272#64, 4272) := by region
  have code' := code.chain .tryAddTip
  rv_run code'
  have one : Apart (r 2 - 128#64 - 4144#64, 4144) (K.chainman + 16#64, 8) :=
    site.above.mono (low.trans part)
  have two : Apart (r 2 - 128#64 - 4144#64, 4144) (mainLock, 40) :=
    ((site.off S (.head _)).mono_right (low.trans part)).symm
  have ⟨_, lock, _, _, shown, _, beside, value, alive⟩ := site
  rv_call (leads_activeState (x := K.state) host site.code lock) with q out step q10
  simp only [activeStateParts, ↓readPut] at step
  have own := lock.own
  have mine : Span p.writable (r 2 - 128#64 - 4144#64) 4144 := by region
  have since : Since H [] [(r 2 - 128#64 - 4144#64, 4144), (mainLock, 40)] 0 heap out :=
    .changes step (List.forall_mem_cons.mpr ⟨used_part used (low.trans part),
      List.forall_mem_singleton.mpr site.taken⟩)
  have state : SelectionAt p H S K V out := here.aside since (List.forall_mem_cons.mpr
    ⟨.inl (low.trans part), List.forall_mem_singleton.mpr (.inr site.off)⟩)
  have clear (s : Word × Nat) (within : Part s (r 2 - 4272#64, 4272))
      (off : Apart (r 2 - 128#64 - 4144#64, 4144) s) : Copy heap out s.1 s.1 s.2 :=
    changes_copy step (List.forall_mem_cons.mpr ⟨off, List.forall_mem_singleton.mpr
      ((site.off S (.head _)).mono_right (within.trans part))⟩)
  replace saved := saved.copied (changes_frozen step (List.forall_mem_cons.mpr
    ⟨mine, List.forall_mem_singleton.mpr own.write⟩))
      (clear (r 2 - 120#64, 8) (by region) (by region))
        (clear (r 2 - 72#64, 72) (by region) (by region))
  have code' := saved.2.1.chain .tryAddTip
  rv_run code' 210
  have total : Since H [] (tryParts K V r) 0 m out :=
    (trail.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans since (by simp)
      (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, low⟩, List.forall_mem_singleton.mpr
        (.inl ⟨_, .tail _ (.head _), .refl⟩)⟩)
  refine try_place cover link stack part saved state known (room.imp fun k all =>
    total.room (k + 1) all) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      fun fin last ⟨W, with_, final⟩ => ⟨W, final, total.trans last (by simp) ?_,
        .inr ⟨ahead, with_.since total⟩⟩
  exact List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, .refl⟩, fun q mem =>
    .inl ⟨q, .tail _ (.tail _ mem), .refl⟩⟩

set_option maxRecDepth 65536 in
/-- `TryAddBlockIndexCandidate` adds the entry at A1 to the candidates of the `Chainstate` at A0,
unless the entry comes before the tip of the active chain. -/
theorem leads_tryAddTip {f g : Word} (host : Host p lib cell m) (code : ChainCode p m)
    (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (part : Part (r 2 - 4272#64, 4272) S) (r10 : r 10 = K.state) (r11 : r 11 = e)
    (here : SelectionAt p H S K V m) (site : ActiveSite p lib H f g S K V m) (known : e ∈ K.known)
    (tip : ∀ k, V.active.getLast? = some k → k ∈ K.known) (room : ∃ k, H.room m (k + 1)) :
    Leads p lib ⟨coreRV64TryAddTipBase, r, m⟩
      (Handed H ⟨coreRV64TryAddTipBase, r, m⟩ (tryParts K V r) fun _ fin =>
        Tried p H S K V e r m fin) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have fields := here.fields
  have first := here.first
  have off := here.below.1.mono part
  have start := fun _ : True => And.intro here (And.intro site (And.intro host code))
  obtain ⟨end_, last⟩ : ∃ x, readLE m (K.state + 96#64) 8 = x := ⟨_, rfl⟩
  have code' := code.chain .tryAddTip
  rv_run code' 48 68
  refine leads_pause (known := fun heap => Changes [(r 2 - 128#64, 128)] m heap ∧
    readLE heap (r 2 - 120#64) 8 = e ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = readLE m cell 8) ⟨by region, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro heap ⟨step, name, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩
  clear code host here site
  obtain ⟨here, site, host, code⟩ := start trivial
  have frame : Part (r 2 - 128#64, 128) (r 2 - 4272#64, 4272) := by region
  have mine : Span p.writable (r 2 - 128#64) 128 := by region
  have used := used_part (here.used S (.head _)) part
  have same : Frozen p m heap := changes_frozen step (List.forall_mem_singleton.mpr mine)
  have wide : Changes [(r 2 - 4272#64, 4272)] m heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩)
  have trail {f : Memory} (wide : Changes [(r 2 - 4272#64, 4272)] m f) :
      Since H [] [(r 2 - 4272#64, 4272)] 0 m f := .changes wide (List.forall_mem_singleton.mpr used)
  have state : SelectionAt p H S K V heap := here.quiet (trail wide)
    (List.forall_mem_singleton.mpr part)
  have site1 := site.quiet wide same part used
  have saved : TrySaved p lib cell e r heap := by
    have guard : Copy m heap cell cell 8 := fixed_copy same guardFixed
    exact ⟨host.frozen same, code.frozen same, name, s1, s8, s9, s18, s19, s20, s21, s22,
      by rv_fact⟩
  cases tail : V.active.getLast? with
  | none =>
    have empty : V.active = [] := List.getLast?_eq_none_iff.mp tail
    have same : V.array = end_ := by
      rw [← last, here.last, empty]
      exact (BitVec.add_zero _).symm
    rw [ite_eq_left same]
    refine try_state cover link stack part saved state site1 known room
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (fun ⟨k, one, _⟩ => ?_) (trail wide)
    rw [tail] at one
    exact nomatch one
  | some k =>
    have inside := tip k tail
    obtain ⟨x, ending, more, shownTip, tipHere, _⟩ := here.tip tail
    obtain rfl : end_ = x := last.symm.trans ending
    rw [ite_eq_right (Ne.symm more)]
    have low : Part (r 2 - 128#64 - 96#64, 96) (r 2 - 4272#64, 4272) := by region
    have place := last_place V.array end_
    obtain ⟨y, ending, _, _, valueTip, _⟩ := state.tip tail
    have keeps : Copy m heap (K.state + 72#64) (K.state + 72#64) 32 := changes_copy wide
      (List.forall_mem_singleton.mpr off)
    obtain rfl : end_ = y := by
      rw [← ending, ← last]
      rv_fact
    rw [← place] at shownTip valueTip
    have real : k ≠ 0#64 := by
      have shown := (here.entries k inside).shown
      exact host.live (by region)
    have code' := saved.2.1.chain .tryAddTip
    have code := saved.2.1
    have host := saved.1
    have slice (a : Word) : Part (a + 40#64, 104) (a, 152) :=
      .at_ (s := (a, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
    have far (a : Word) (mem : a ∈ K.known) : Apart (r 2 - 128#64 - 96#64, 96) (a + 40#64, 104) :=
      ((here.below.2.2.2.2.2 a mem).mono (low.trans part)).mono_right (slice a)
    have farTip := far k inside
    have farMine := far e known
    rv_run code' 56 68
    rw [ite_eq_right real]
    rv_run code'
    rv_call (leads_rankCompare (one := (state.entries e known).rank)
      (two := (state.entries k inside).rank)) host code.header code.uint with v out step result
    rw [frame_place] at step
    have compared : Span p.writable (r 2 - 128#64 - 96#64) 96 := by region
    have kept : Frozen p heap out := changes_frozen step (List.forall_mem_singleton.mpr compared)
    replace saved := saved.copied kept
      (changes_copy step (List.forall_mem_singleton.mpr (by region)))
        (changes_copy step (List.forall_mem_singleton.mpr (by region)))
    have more : Changes [(r 2 - 4272#64, 4272)] heap out :=
      step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)
    have owned := used_part (state.used S (.head _)) part
    replace site1 := site1.quiet more kept part owned
    replace state := state.quiet (W := [(r 2 - 4272#64, 4272)]) (.changes more
      (List.forall_mem_singleton.mpr owned)) (List.forall_mem_singleton.mpr part)
    have total := trail (wide.trans more)
    rv_run code' 68 110
    by_cases less : K.tree.ranks.Less e k
    · rw [flag, decide_eq_true less, ite_eq_right (by decide)]
      exact try_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps) ⟨V, state,
        (total.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide),
          .inl ⟨⟨k, tail, less⟩, rfl⟩⟩
    · rw [flag, decide_eq_false less, ite_eq_left (by decide)]
      refine try_state cover link stack part saved state site1 known room
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (fun ⟨x, one, under⟩ => ?_) total
      obtain rfl := Option.some.inj (tail.symm.trans one)
      exact less under

end BtcLean.Impl.ISA.RV64.Chain
