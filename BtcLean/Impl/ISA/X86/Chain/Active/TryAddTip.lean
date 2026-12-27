import BtcLean.Impl.ISA.RV64.Chain.Active.TryAddTip
import BtcLean.Impl.ISA.X86.Chain.Active.ActiveSite
import BtcLean.Impl.ISA.X86.Chain.Active.ActiveState
import BtcLean.Impl.ISA.X86.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.X86.Chain.Tips.TipInsert

/-!
  # A new candidate for the best chain in Core on x86-64

  When the node has a new block with all its ancestors, `TryAddBlockIndexCandidate` adds the block
  to the set of candidates, unless the block comes before the tip of the active chain.

  Checked claims:
  * `leads_tryAddTip`: the function adds the entry exactly in this case. The theorem is for the
    active `Chainstate`. Core has a second one only while it checks a snapshot.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Behind ChainPlace ChainView SelectionAt Side Since TipSpot WithTip
  changes_copy changes_frozen fixed_copy flag granted_own links node_part setParts side_copied
  tip_joined tip_number tip_ready unused_grant used_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {S c : Word × Nat}
  {fs e y b : Word} {K : ChainPlace} {V : ChainView} {r u : Nat → Word} {m mid heap : Memory}
  {f g : Flags} {xs ys : List Word}

/-- What the function may change. -/
abbrev tryParts (K : ChainPlace) (V : ChainView) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4248#64, 4248) :: (mainLock, 40) :: setParts (K.state + 160#64) V.tips.list

/-- The state after the function. -/
def Tried (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (K : ChainPlace)
    (V : ChainView) (e : Word) (r : Nat → Word) (m fin : Memory) : Prop :=
  ∃ W, SelectionAt (user p) H S K W fin ∧ Since H [] (tryParts K V r) 1 m fin ∧
    (Behind K V e ∧ W = V ∨ ¬Behind K V e ∧ WithTip H V e m W)

/-- The end of the function. -/
private abbrev TryEnd (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (fs : Word)
    (K : ChainPlace) (V : ChainView) (e : Word) (r : Nat → Word) (f : Flags) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64TryAddTipBase, r, f, m, fs⟩ (tryParts K V r) fun _ fin =>
    Tried p H S K V e r m fin

/-- The code and the saved registers. -/
private def TrySaved (p : Permissions) (fs e : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  ChainCode p heap ∧ readLE heap (r 4 - 80#64) 8 = e ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
private theorem TrySaved.copied (saved : TrySaved p fs e r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (one : Copy mid heap (r 4 - 80#64) (r 4 - 80#64) 8)
    (two : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) : TrySaved p fs e r m heap := by
  obtain ⟨code, name, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_fact⟩

/-- What the caller provides. -/
private def TrySite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (S : Word × Nat)
    (fs : Word) (K : ChainPlace) (e : Word) (r : Nat → Word) (m : Memory) : Prop :=
  Host p lib fs ∧ TipCover p lib H ∧ Canonical (readLE m (r 4) 8) ∧
    Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4248) ∧ Shown (reads p) 8 (r 4, 8) ∧
      Part (r 4 - 4248#64, 4256) S ∧ e ∈ K.known ∧ ∃ k, H.room m (k + 1)

/-- The part of the stack below the frame. -/
private abbrev under (r : Nat → Word) : Word × Nat := (r 4 - 4248#64, 4168)

/-- The memory between two calls, before the function adds the entry. -/
private def TryState (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (fs : Word)
    (K : ChainPlace) (V : ChainView) (e : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  TrySaved p fs e r m heap ∧ SelectionAt (user p) H S K V heap ∧
    Since H [] (tryParts K V r) 0 m heap

/-- It survives a step that uses the stack below the frame. -/
private theorem TryState.step (state : TryState p H S fs K V e r m mid)
    (site : TrySite p lib H S fs K e r m) (step : Changes [c] mid heap)
    (inner : Part c (under r)) : TryState p H S fs K V e r m heap := by
  obtain ⟨host, _, _, stack, _, part, _⟩ := site
  obtain ⟨saved, here, trail⟩ := state
  have low : Part (under r) (r 4 - 4248#64, 4248) := .head (by decide)
  have wide : Part (under r) (r 4 - 4248#64, 4256) := .head (by decide)
  have quiet : Since H [] [c] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (here.used S (.head _))
      ((inner.trans wide).trans part)))
  have mine : RV64.Span (writes p) (r 4 - 4248#64) 4168 := by region
  replace step : Changes [under r] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inner⟩)
  exact ⟨saved.copied host (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr mine))
    (changes_copy step (List.forall_mem_singleton.mpr (by region)))
    (changes_copy step (List.forall_mem_singleton.mpr (by region))),
    here.quiet quiet (List.forall_mem_singleton.mpr ((inner.trans wide).trans part)),
    trail.after quiet (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, inner.trans low⟩))⟩

/-- The registers after the comparison with the tip. -/
private def TryRegs (K : ChainPlace) (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 88#64 ∧ u 3 = K.state ∧ Forward u

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem try_exit (site : TrySite p lib H S fs K e r m) (saved : TrySaved p fs e r m heap)
    (u4 : u 4 = r 4 - 88#64) (df : Forward u) (done : Tried p H S K V e r m heap) :
    Leads p lib ⟨coreAMD64TryAddTipBase + 154#64, u, g, heap, fs⟩
      (TryEnd p H S fs K V e r f m) := by
  obtain ⟨host, _, link, stack, top, _⟩ := site
  obtain ⟨code, name, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tryAddTip
  x_run code'
  x_run code'
  have ⟨_, _, total, _⟩ := done
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) total.keeps done

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem try_node (site : TrySite p lib H S fs K e r m)
    (state : TryState p H S fs K V e r m heap) (ahead : ¬Behind K V e)
    (spot : TipSpot K.tree.ranks V.tips (K.state + 160#64) V.key e y b xs ys heap)
    (regs : TryRegs K r u) (u5 : u 5 = y) (u13 : (u 13).setWidth 32 = b.setWidth 32)
    (u14 : u 14 = e) (u15 : u 15 = K.state + 160#64) :
    Leads p lib ⟨coreAMD64TryAddTipBase + 343#64, u, g, heap, fs⟩
      (TryEnd p H S fs K V e r f m) := by
  have place : K.state + 160#64 + 32#64 = K.state + 192#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨host, cover, link, stack, top, part, known, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u3, df⟩ := regs
  have gap := fun q mem => (state.2.1.below.2.2.2.1 q mem).mono part
  have low : Part (r 4 + 18446744073709551520#64 - 4096#64, 4104) (r 4 - 4248#64, 4256) := by region
  have small : Part (r 4 + 18446744073709551520#64 - 4096#64, 4104) (r 4 - 4248#64, 4248) := by
    region
  have clearLow := fun q mem => (gap q mem).mono low
  have code' := state.1.1.chain .tryAddTip
  x_run code'
  refine leads_pause (known := fun h => Changes [(r 4 - 96#64, 8)] heap h ∧
    readLE h (r 4 - 96#64) 8 = 4144833#64) ⟨by region, by x_fact⟩ ?_
  clear code'
  rintro e0 ⟨push, ret⟩
  replace spot : TipSpot K.tree.ranks V.tips (K.state + 160#64) V.key e y b xs ys e0 := by
    obtain ⟨order, before, after, side⟩ := spot
    exact ⟨order, before, after, side_copied side order fun x mem => changes_copy push
      (List.forall_mem_singleton.mpr ((gap _ (node_part mem)).mono (by region)))⟩
  replace state := state.step site push (by region)
  clear push
  have ⟨saved, here, trail⟩ := state
  have ⟨code, _⟩ := saved
  have nodes := here.tips
  have own : Owned (reads p) (writes p) 8 (K.state + 160#64, 40) := nodes.object
  have full : H.Owned e0 (r 4 - 4248#64) 4256 := used_part (here.used S (.head _)) part
  have taken : H.Owned e0 (r 4 + 18446744073709551520#64 - 4096#64) 4104 := used_part full low
  x_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room.imp fun _ all => trail.room _ all)) with q out same1 kept1 grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have ownNode : Owned (reads p) (writes p) 16 (a, 40) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  replace grant := grant_wider grant (S := [(r 4 + 18446744073709551520#64 - 4096#64, 4104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have stackNode : Apart (r 4 + 18446744073709551520#64 - 4096#64, 4104) (a, 40) :=
    (fresh.apart taken).symm
  have code' := code.chain .tryAddTip
  x_run code'
  refine leads_pause (known := fun h => ∃ mid, Changes [(a + 32#64, 8)] out mid ∧
    readLE mid (a + 32#64) 8 = e ∧ Changes [(r 4 - 96#64, 8)] mid h ∧
    readLE h (r 4 - 96#64) 8 = 4144854#64 ∧ ChainCode p h ∧ Frozen (user p) e0 h)
    ⟨Btcd.RiscV.storeLE 8 out (a + 32#64) e, by region, by x_fact,
      changes_store (fun _ _ => rfl) (by region) (.head _) _, by x_fact, code, same1⟩ ?_
  clear code code' same1
  rintro h ⟨mid, stores, value, push, ret, code, same⟩
  obtain ⟨movable, tree, side⟩ := tip_ready nodes clearLow taken grant stores spot
  have order := spot.1
  have still (b : Word) (mem : b ∈ (K.state + 160#64) :: V.tips.list) : Copy mid h b b 32 := by
    refine changes_copy push (List.forall_mem_singleton.mpr
      (((gap (b, 40) ?_).mono (by region)).mono_right (.head (by decide))))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact node_part mem
  replace tree := tree.copied (still _ (.head _)) fun x mem => still x (.tail _ mem)
  replace side := side_copied side order fun x mem => changes_copy push
    (List.forall_mem_singleton.mpr ((gap _ (node_part mem)).mono (by region)))
  rw [Side] at side
  have edi : BitVec.setWidth 64 (BitVec.setWidth 32 (u 13)) = b := by
    rw [u13]
    rcases side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  x_call (leads_graft (t := V.tips) (h := K.state + 160#64) (x := a) (xs := xs) (ys := ys)
    cover.trees (place := by simp only [↓readPut, edi]; exact side)) with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  replace linked : Changes ((r 4 + 18446744073709551520#64 - 4096#64, 4104) ::
      (a :: (K.state + 160#64) :: V.tips.list).map links) mid fin :=
    (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        fun q mem => ⟨q, .tail _ mem, .refl⟩⟩))
  have number := tip_number nodes clearLow grant stores linked
  have count : readLE e0 (K.state + 192#64) 8 = BitVec.ofNat 64 V.tips.list.length := here.count
  rw [place] at number
  have code' := code.chain .tryAddTip
  x_run code' 154
  refine leads_pause (known := fun h => Changes [(K.state + 160#64 + 32#64, 8)] fin h ∧
    Frozen (user p) e0 h ∧ readLE h (K.state + 192#64) 8 =
      BitVec.ofNat 64 (V.tips.list.length + 1)) ⟨by region, same, ?_⟩ ?_
  · rw [BitVec.ofNat_add]
    x_fact
  clear code code' same
  rintro last ⟨counted, same, count1⟩
  obtain ⟨added, total⟩ := tip_joined
    (S := (r 4 - 4248#64, 4248) :: setParts (K.state + 160#64) V.tips.list) .refl nodes clearLow
      taken here.sorted spot grant stores value linked counted tree' order' (by rwa [place])
        (List.forall_mem_cons.mpr ⟨⟨_, .head _, small⟩, fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)
  obtain ⟨W, with_, final, step⟩ := here.added (.trans (.head (by decide)) part) known added
  have clear (s : Word × Nat) (within : Part s (r 4 - 4248#64, 4256))
      (off : Apart (r 4 + 18446744073709551520#64 - 4096#64, 4104) s) :
      Copy e0 last s.1 s.1 s.2 :=
    total.copy (used_part full within) (List.forall_mem_cons.mpr
      ⟨off, fun q mem => ((gap q mem).mono within).symm⟩)
  refine try_exit site (saved.copied host same (clear (r 4 - 80#64, 8) (by region) (by region))
    (clear (r 4 - 64#64, 72) (by region) (by region))) (by x_fact) (by x_fact)
      ⟨W, final, trail.trans step (by simp) ?_, .inr ⟨ahead, with_.since trail⟩⟩
  exact List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, .refl⟩, fun q mem =>
    .inl ⟨q, .tail _ (.tail _ mem), .refl⟩⟩

set_option maxRecDepth 65536 in
/-- The function searches the place of the entry and adds it. -/
private theorem try_place (site : TrySite p lib H S fs K e r m)
    (state : TryState p H S fs K V e r m heap) (ahead : ¬Behind K V e) (regs : TryRegs K r u) :
    Leads p lib ⟨coreAMD64TryAddTipBase + 288#64, u, g, heap, fs⟩
      (TryEnd p H S fs K V e r f m) := by
  have ⟨host, cover, link, stack, top, part, known, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u3, df⟩ := regs
  have clear := fun q mem => (state.2.1.below.2.2.2.1 q mem).mono part
  have code' := state.1.1.chain .tryAddTip
  x_run code'
  refine leads_pause (known := fun h => Changes [(r 4 - 96#64, 8)] heap h ∧
    readLE h (r 4 - 96#64) 8 = 4144788#64) ⟨by region, by x_fact⟩ ?_
  clear code'
  rintro e0 ⟨push, ret⟩
  replace state := state.step site push (by region)
  clear push
  have ⟨⟨code, name, _⟩, here, _⟩ := state
  have low : Part (r 4 + 18446744073709551520#64 - 152#64, 152) (r 4 - 4248#64, 4256) := by region
  have shown : Shown (reads p) 8 (r 4 - 80#64, 8) := by region
  have search := here.search (Q := (r 4 + 18446744073709551520#64 - 152#64, 152))
    (a := r 4 - 80#64) (low.trans part) known shown name (by region)
  x_call (leads_tipPlace (site := search) (sorted := here.sorted) (r7 := by
    simp only [↓readPut, BitVec.add_assoc]; rfl) (r6 := by simp only [↓readPut]; bv_decide)) host
      code with q e1 changes placed
  have copies (x : Word) (mem : x ∈ V.tips.list) : Copy e0 e1 x x 40 := changes_copy changes
    (List.forall_mem_singleton.mpr ((clear (x, 40) (node_part mem)).mono (by region)))
  replace state := state.step site changes (by region)
  clear changes ret search
  have ⟨⟨code, name, _⟩, here, trail⟩ := state
  have code' := code.chain .tryAddTip
  rcases placed with ⟨none, mem, same⟩ | ⟨q0, some, b, xs, ys, spot⟩
  · x_run code' 154
    exact try_exit site state.1 (by x_fact) (by x_fact) ⟨V, here, trail.less (by decide),
      .inr ⟨ahead, _, _, rfl, .inl ⟨List.mem_map.mpr ⟨_, mem, same⟩, rfl, rfl⟩⟩⟩
  · have ⟨order, before, after, side⟩ := spot
    x_run code' 320
    refine leads_branch (fun none => absurd none some) fun _ => ?_
    x_run code' 343 432
    x_run code' 343 437
    by_cases other : q 2 = K.state + 160#64
    · have one : b = 1#64 := by
        rcases side with ⟨b1, _⟩ | ⟨_, last, _⟩
        · exact b1
        · have mem : K.state + 160#64 ∈ V.tips.list := by
            rw [order, ← other]
            exact List.mem_append_left _ (List.mem_of_getLast? last)
          exact absurd mem (List.nodup_cons.mp here.tips.nodup).1
      subst one
      refine leads_branch (fun _ => ?_) fun ne => absurd other ne
      exact try_node site state ahead spot ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
        (by x_fact) (by x_fact) (by x_fact)
    · have ⟨mem, sides⟩ : q 2 ∈ V.tips.list ∧ (b = 1#64 ∧ K.tree.ranks.Less e (V.key (q 2)) ∨
          b = 0#64 ∧ ¬K.tree.ranks.Less e (V.key (q 2))) := by
        rw [order]
        rcases side with ⟨b1, ⟨_, same⟩ | ⟨head, _⟩⟩ | ⟨b0, last, _⟩
        · exact absurd same other
        · have mem := List.mem_of_mem_head? head
          exact ⟨List.mem_append_right _ mem, .inl ⟨b1, after _ mem⟩⟩
        · have mem := List.mem_of_getLast? last
          exact ⟨List.mem_append_left _ mem, .inr ⟨b0,
            K.tree.ranks.less_asymm (before _ mem)⟩⟩
      refine leads_branch (fun same => absurd same other) fun _ => ?_
      have own : Owned (reads p) (writes p) 8 (q 2, 40) := here.tips.own _ mem
      have holds := here.tips.holds _ mem
      x_run code'
      refine leads_pause (known := fun h => Changes [(r 4 - 96#64, 8)] e1 h ∧
        readLE h (r 4 - 96#64) 8 = 4144932#64) ⟨by region, by x_fact⟩ ?_
      clear code code' holds
      rintro e2 ⟨push, ret⟩
      have small : Part (r 4 - 184#64, 88) (r 4 - 4248#64, 4256) := by region
      have slice (a : Word) : Part (a + 40#64, 104) (a, 152) :=
        .at_ (s := (a, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
      have far (a : Word) (mem : a ∈ K.known) : Apart (r 4 - 184#64, 88) (a + 40#64, 104) :=
        ((here.below.2.2.2.2.2 a mem).mono (small.trans part)).mono_right (slice a)
      have farKey := far _ (here.known _ mem)
      have farMine := far e known
      have ⟨⟨code, _⟩, here2, _⟩ := state.step site push (by region)
      x_call (leads_rankCompare (one := (here2.entries e known).rank)
        (two := (here2.entries _ (here.known _ mem)).rank)) host code.header code.uint
        with v e3 step result
      replace step : Changes [(r 4 - 184#64, 96)] e1 e3 :=
        (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
          (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      clear push ret code here2
      have copies (x : Word) (mem : x ∈ V.tips.list) : Copy e1 e3 x x 40 := changes_copy step
        (List.forall_mem_singleton.mpr ((clear (x, 40) (node_part mem)).mono (by region)))
      replace state := state.step site step (by region)
      have code' := state.1.1.chain .tryAddTip
      x_run code' 343
      exact try_node site state ahead ⟨order, before, after, side_copied side order copies⟩
        ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by
          rcases sides with ⟨rfl, less⟩ | ⟨rfl, less⟩ <;> simp [↓readPut, result, less, flag])
        (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The entry does not come before the tip. The function finds that its `Chainstate` is the active
one. -/
private theorem try_state (site : TrySite p lib H S fs K e r m)
    (state : TryState p H S fs K V e r m heap) (active : ActiveSite p lib H S K V heap)
    (ahead : ¬Behind K V e) (regs : TryRegs K r u) :
    Leads p lib ⟨coreAMD64TryAddTipBase + 78#64, u, g, heap, fs⟩
      (TryEnd p H S fs K V e r f m) := by
  have ⟨host, cover, link, stack, top, part, known, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u3, df⟩ := regs
  have ⟨⟨code, _⟩, here, _⟩ := state
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
  have pointer : Shown (reads p) 8 (K.state + 80#64, 8) := by region
  have chainman := here.chainman
  have code' := code.chain .tryAddTip
  x_run code'
  refine leads_pause (known := fun h => Changes [(r 4 - 96#64, 8)] heap h ∧
    readLE h (r 4 - 96#64) 8 = 4144567#64) ⟨by region, by x_fact⟩ ?_
  clear code code' chainman
  rintro e0 ⟨push, ret⟩
  have tiny : Part (r 4 - 96#64, 8) (r 4 - 4248#64, 4256) := by region
  have mine : RV64.Span (writes p) (r 4 - 96#64) 8 := by region
  replace active := active.quiet push (changes_frozen (p := user p) push
    (List.forall_mem_singleton.mpr mine)) (tiny.trans part)
      (used_part (here.used S (.head _)) (tiny.trans part))
  replace state := state.step site push (by region)
  clear push here
  have ⟨saved, here, trail⟩ := state
  have ⟨linked, lock, taken, off, shown, above, beside, value, alive⟩ := active
  have own := lock.own
  have low : Part (r 4 - 4248#64, 4160) (r 4 - 4248#64, 4256) := .head (by decide)
  have lockGap : Apart (r 4 - 4248#64, 4256) (mainLock, 40) :=
    ((off S (.head _)).mono_right part).symm
  have one : Apart (r 4 - 4248#64, 4256) (K.chainman + 16#64, 8) := above.mono part
  x_call (leads_activeState (x := K.state)) host linked lock with q e1 step q0
  simp only [activeStateParts, ↓readPut] at step
  replace step : Changes [(r 4 - 4248#64, 4152), (mainLock, 40)] e0 e1 :=
    step.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)
  have wide : Part (r 4 - 4248#64, 4152) (r 4 - 4248#64, 4256) := .head (by decide)
  have since : Since H [] [(r 4 - 4248#64, 4152), (mainLock, 40)] 0 e0 e1 := .changes step
    (List.forall_mem_cons.mpr ⟨used_part (here.used S (.head _)) (wide.trans part),
      List.forall_mem_singleton.mpr taken⟩)
  have mine : RV64.Span (writes p) (r 4 - 4248#64) 4152 := by region
  have clear (s : Word × Nat) (within : Part s (r 4 - 4248#64, 4256))
      (off : Apart (r 4 - 4248#64, 4152) s) : Copy e0 e1 s.1 s.1 s.2 :=
    changes_copy step (List.forall_mem_cons.mpr ⟨off, List.forall_mem_singleton.mpr
      (lockGap.mono within).symm⟩)
  replace saved := saved.copied host (changes_frozen (p := user p) step (List.forall_mem_cons.mpr
    ⟨mine, List.forall_mem_singleton.mpr own.write⟩))
      (clear (r 4 - 80#64, 8) (by region) (by region))
        (clear (r 4 - 64#64, 72) (by region) (by region))
  replace here := here.aside since (List.forall_mem_cons.mpr
    ⟨.inl (wide.trans part), List.forall_mem_singleton.mpr (.inr off)⟩)
  replace trail := trail.after since (List.forall_mem_cons.mpr
    ⟨.inl ⟨_, .head _, .head (by decide)⟩, List.forall_mem_singleton.mpr
      (.inl ⟨_, .tail _ (.head _), .refl⟩)⟩)
  clear step since clear ret
  have code' := saved.1.chain .tryAddTip
  x_run code' 288
  exact try_place site ⟨saved, here, trail⟩ ahead ⟨by x_fact, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- `TryAddBlockIndexCandidate` adds the entry at RSI to the candidates of the `Chainstate` at RDI,
unless the entry comes before the tip of the active chain. -/
theorem leads_tryAddTip (host : Host p lib fs) (code : ChainCode p m) (cover : TipCover p lib H)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4248)) (top : Shown (reads p) 8 (r 4, 8))
    (part : Part (r 4 - 4248#64, 4256) S) (r7 : r 7 = K.state) (r6 : r 6 = e)
    (here : SelectionAt (user p) H S K V m) (active : ActiveSite p lib H S K V m)
    (known : e ∈ K.known) (tip : ∀ k, V.active.getLast? = some k → k ∈ K.known)
    (room : ∃ k, H.room m (k + 1)) :
    Leads p lib ⟨coreAMD64TryAddTipBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64TryAddTipBase, r, f, m, fs⟩ (tryParts K V r) fun _ fin =>
        Tried p H S K V e r m fin) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have site : TrySite p lib H S fs K e r m :=
    ⟨host, cover, link, stack, top, part, known, room⟩
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := here.fields
  have first := here.first
  obtain ⟨z, last⟩ : ∃ z, readLE m (K.state + 96#64) 8 = z := ⟨_, rfl⟩
  have off : Apart (r 4 - 4248#64, 4256) (K.state + 72#64, 32) := here.below.1.mono part
  have code' := code.chain .tryAddTip
  x_run code' 50 78
  refine leads_pause (known := fun h => Changes [(r 4 - 80#64, 80)] m h ∧
    TrySaved p fs e r m h) ⟨by region, code, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code code'
  rintro heap ⟨step, saved⟩
  have frame : Part (r 4 - 80#64, 80) (r 4 - 4248#64, 4256) := by region
  have mine : RV64.Span (writes p) (r 4 - 80#64) 80 := by region
  have used : H.Owned m (r 4 - 80#64) 80 := used_part (here.used S (.head _)) (frame.trans part)
  have trail : Since H [] [(r 4 - 80#64, 80)] 0 m heap := .changes step
    (List.forall_mem_singleton.mpr used)
  replace active := active.quiet step (changes_frozen (p := user p) step
    (List.forall_mem_singleton.mpr mine)) (frame.trans part) used
  have empty := here.last
  have state : TryState p H S fs K V e r m heap := ⟨saved, here.quiet trail
    (List.forall_mem_singleton.mpr (frame.trans part)), trail.parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)⟩
  cases tail : V.active.getLast? with
  | none =>
    have same : V.array = z := by
      rw [← last, empty, List.getLast?_eq_none_iff.mp tail]
      exact (BitVec.add_zero _).symm
    refine leads_branch (fun _ => ?_) fun ne => absurd same ne
    refine try_state site state active (fun ⟨k, one, _⟩ => ?_) ⟨by x_fact, by x_fact, by x_fact⟩
    rw [tail] at one
    exact nomatch one
  | some k =>
    have inside := tip k tail
    have same : Copy m heap (K.state + 96#64) (K.state + 96#64) 8 := changes_copy step
      (List.forall_mem_singleton.mpr ((off.mono frame).mono_right (by region)))
    clear empty here first
    have ⟨⟨code, name, _⟩, here, _⟩ := state
    obtain ⟨x, ending, more, shownTip, tipHere, _⟩ := here.tip tail
    obtain rfl : z = x := by
      rw [← ending, ← last]
      x_fact
    have shownTip : Shown (reads p) 8 (z - 8#64, 8) := shownTip
    have real : k ≠ 0#64 := by
      have shown : Shown (reads p) 8 (k, 152) := (here.entries k inside).shown
      exact host.live (by region)
    clear same step last ending
    refine leads_branch (fun same => absurd same (Ne.symm more)) fun _ => ?_
    have code' := code.chain .tryAddTip
    x_run code' 59 78
    rw [ite_eq_right real]
    x_run code'
    refine leads_pause (known := fun h => Changes [(r 4 - 96#64, 8)] heap h ∧
      readLE h (r 4 - 96#64) 8 = 4144554#64) ⟨by region, by x_fact⟩ ?_
    clear code code' tipHere shownTip
    rintro e0 ⟨push, ret⟩
    have ⟨⟨code, _⟩, here0, _⟩ := state.step site push (by region)
    have low : Part (r 4 - 184#64, 96) (r 4 - 4248#64, 4256) := by region
    have small : Part (r 4 - 184#64, 88) (r 4 - 4248#64, 4256) := by region
    have slice (a : Word) : Part (a + 40#64, 104) (a, 152) :=
      .at_ (s := (a, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
    have far (a : Word) (mem : a ∈ K.known) : Apart (r 4 - 184#64, 88) (a + 40#64, 104) :=
      ((here.below.2.2.2.2.2 a mem).mono (small.trans part)).mono_right (slice a)
    have farTip := far k inside
    have farMine := far e known
    x_call (leads_rankCompare (one := (here0.entries e known).rank)
      (two := (here0.entries k inside).rank)) host code.header code.uint with v e1 step result
    replace step : Changes [(r 4 - 184#64, 96)] heap e1 :=
      (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
        (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
    clear push ret code here0
    have mine : RV64.Span (writes p) (r 4 - 184#64) 96 := by region
    replace active := active.quiet step (changes_frozen (p := user p) step
      (List.forall_mem_singleton.mpr mine)) (low.trans part)
        (used_part (here.used S (.head _)) (low.trans part))
    replace state := state.step site step (by region)
    have code' := state.1.1.chain .tryAddTip
    by_cases less : K.tree.ranks.Less e k
    · replace result : (v 0).setWidth 8 = 1#8 := by simpa [less, flag] using result
      x_run code' 78 154
      rw [result, ite_eq_right (by decide)]
      exact try_exit site state.1 (by x_fact) (by x_fact) ⟨V, state.2.1,
        state.2.2.less (by decide), .inl ⟨⟨k, tail, less⟩, rfl⟩⟩
    · replace result : (v 0).setWidth 8 = 0#8 := by simpa [less, flag] using result
      x_run code' 78 154
      rw [result, ite_eq_left (by decide)]
      refine try_state site state active (fun ⟨x, one, under⟩ => ?_)
        ⟨by x_fact, by x_fact, by x_fact⟩
      obtain rfl := Option.some.inj (tail.symm.trans one)
      exact less under

end BtcLean.Impl.ISA.X86.Chain
