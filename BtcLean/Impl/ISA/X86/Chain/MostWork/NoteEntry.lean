import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Grown
import BtcLean.Impl.ISA.X86.Chain.EntryInsert
import BtcLean.Impl.ISA.X86.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Tips.TipCover

/-!
  # The mark on an entry above a failed block in Core on x86-64

  Checked claims:
  * `leads_noteEntry`: the program sets the flag for a failed ancestor, and it adds the entry to
    the set of changed entries.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Extended Movable Place PointersAt SelectionAt
  SetHeader Shape Side Since Usable apart_ne changes_copy changes_frozen copy_keep copy_trans
  granted_own links movable_cons movingParts node_part setParts side_copied unmarked unmarked_mark
  unused_grant used_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs e : Word} {K : ChainPlace}
  {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {g : Flags} {c : Nat}

/-- The state after the mark on the entry `e`. -/
def Noted (p : Permissions) (H : Heap (UserData p)) (fs : Word) (K : ChainPlace) (V : ChainView)
    (r : Nat → Word) (m : Memory) (V' : ChainView) (e : Word) (u : Nat → Word) (heap : Memory)
    (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ D key c, Selecting p H fs K V r m (V'.mark e D key) c fin ∧ v 4 = r 4 - 168#64 ∧
    Keeps saved v u ∧ Forward v ∧ Copy heap fin (r 4 - 104#64) (r 4 - 104#64) 16

/-- The stack that the program and the library use for the new node. -/
private abbrev noteStack (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 4280#64, 4112), (r 4 - 128#64, 24)]

set_option maxRecDepth 65536 in
/-- The program makes a node for the entry in R15 and links it. -/
private theorem note_node {h y flag : Word} {t : Shape} {key : Word → Word} {xs ys : List Word}
    (host : Host p lib fs) (cover : TipCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456))
    (taken : H.Owned heap (selectStack r).1 (selectStack r).2) (code : ChainCode p heap)
    (set : PointersAt (user p) H h t key heap)
    (gap : ∀ q ∈ setParts h t.list, Apart (selectStack r) q) (room : ∃ k, H.room heap (k + 1))
    (place : Place t h key e y xs ys heap) (side : Side t h y flag xs ys heap)
    (held : readLE heap (r 4 - 144#64) 4 = flag) (u4 : u 4 = r 4 - 168#64) (u2 : u 2 = y)
    (u1 : u 1 = h) (u15 : u 15 = e) (u11 : u 11 + 128#64 = h) (df : Forward u) :
    Leads p lib ⟨coreAMD64FindMostWorkBase + 461#64, u, g, heap, fs⟩
      (Reached (coreAMD64FindMostWorkBase + 365#64) fs fun v fin => ∃ D key',
        PointersAt (user p) H h D key' fin ∧ Extended H heap t key e D key' ∧
          Since H [] (noteStack r ++ setParts h t.list) 1 heap fin ∧ Frozen (user p) heap fin ∧
            v 4 = r 4 - 168#64 ∧ Keeps saved v u ∧ Forward v) := by
  subst u11
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have object : Owned (reads p) (writes p) 8 (u 11 + 128#64, 40) := set.object
  have objectGap : Apart (r 4 - 4456#64, 4464) (u 11 + 128#64, 40) := gap _ (.head _)
  have low : Part (r 4 + 18446744073709551440#64 - 4096#64, 4104) (r 4 - 4456#64, 4464) := by
    region
  have code' := code.chain .findMostWork
  x_run code'
  refine leads_pause (known := fun e1 => Changes [(r 4 - 176#64, 8), (r 4 - 128#64, 24)] heap e1 ∧
    readLE e1 (r 4 - 112#64) 8 = u 11 ∧ readLE e1 (r 4 - 120#64) 8 = y ∧
    readLE e1 (r 4 - 128#64) 8 = u 11 + 128#64 ∧ readLE e1 (r 4 - 144#64) 4 = flag ∧
    readLE e1 (r 4 - 176#64) 8 = 4143574#64 ∧ ChainCode p e1)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, code⟩ ?_
  clear code code'
  rintro mid ⟨stores0, s11, s2, s1, held, ret, code⟩
  have pushes : ∀ q ∈ [(r 4 - 176#64, 8), (r 4 - 128#64, 24)], Part q (selectStack r) :=
    List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩
  have same0 : Frozen (user p) heap mid := by
    have one : RV64.Span (writes p) (r 4 - 176#64) 8 := by region
    have two : RV64.Span (writes p) (r 4 - 128#64) 24 := by region
    exact changes_frozen (p := user p) stores0
      (List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩)
  have first : Since H [] [(r 4 - 176#64, 8), (r 4 - 128#64, 24)] 0 heap mid :=
    .changes stores0 fun q mem => used_part taken (pushes q mem)
  have set0 : PointersAt (user p) H (u 11 + 128#64) t key mid := set.since first
    fun q inside s mem => (gap s mem).mono (pushes q inside)
  have lowTaken : H.Owned mid (r 4 + 18446744073709551440#64 - 4096#64) 4104 :=
    first.owned (used_part taken low)
  have local_ : Part (r 4 - 144#64, 40) (selectStack r) := by region
  have slotsTaken : H.Owned mid (r 4 - 144#64) 40 := first.owned (used_part taken local_)
  x_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room.imp fun _ all => first.room _ all)) with q out same1 kept1 grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (a, 40) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have grant := grant_wider grant (S := [(r 4 + 18446744073709551440#64 - 4096#64, 4104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have step := Since.grant grant
  have set1 : PointersAt (user p) H (u 11 + 128#64) t key out := set0.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono low)
  have away (q : Word × Nat) (mem : q ∈ setParts (u 11 + 128#64) t.list) : Apart (a, 40) q :=
    fresh.apart (set0.used q mem)
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (u 11 + 128#64) t.list := by
    simp [setParts, mem]
  have stackNode : Apart (r 4 + 18446744073709551440#64 - 4096#64, 4104) (a, 40) :=
    (fresh.apart lowTaken).symm
  have slotsNode : Apart (r 4 - 144#64, 40) (a, 40) := (fresh.apart slotsTaken).symm
  have slots : Copy mid out (r 4 - 144#64) (r 4 - 144#64) 40 := step.copy slotsTaken
    (List.forall_mem_singleton.mpr (by region))
  have code' := code.chain .findMostWork
  x_run code'
  refine leads_pause (known := fun e2 => ∃ mid1, Changes [(a + 32#64, 8)] out mid1 ∧
    readLE mid1 (a + 32#64) 8 = e ∧ Changes [(r 4 - 176#64, 8)] mid1 e2 ∧
    readLE e2 (r 4 - 112#64) 8 = u 11 ∧ readLE e2 (r 4 - 176#64) 8 = 4143600#64 ∧
    ChainCode p e2 ∧ Frozen (user p) heap e2)
    ⟨Btcd.RiscV.storeLE 8 out (a + 32#64) e, by region, by x_fact,
      changes_store (fun _ _ => rfl) (by region) (.head _) _, by x_fact, by x_fact, code, same0⟩ ?_
  clear code code' same0
  rintro e2 ⟨mid1, stores, value, pushed, s11', ret, code, same⟩
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have top : Part (r 4 - 176#64, 8) (selectStack r) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy heap e2 x x 40 := by
    have clear := gap _ (node x mem)
    refine copy_keep (copy_keep (copy_trans (step.copy (set0.used _ (node x mem))
      (List.forall_mem_singleton.mpr (clear.mono low))) (changes_copy stores0
        fun q inside => clear.mono (pushes q inside))) stores
          (List.forall_mem_singleton.mpr ((away _ (node x mem)).mono slice))) pushed
            (List.forall_mem_singleton.mpr (clear.mono top))
  have side := side_copied side place.1 nodes
  have movable : Movable (user p) (r 4 + 18446744073709551440#64 - 4096#64, 4104)
      (a :: (u 11 + 128#64) :: t.list) := by
    refine movable_cons (set0.movable fun q mem => (gap q mem).mono low)
      (show Owned (reads p) (writes p) 8 (a, 32) by region)
      (stackNode.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (u 11 + 128#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have still (b : Word) (mem : (b, 40) ∈ setParts (u 11 + 128#64) t.list) :
      Copy out e2 b b 32 := by
    refine copy_keep (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ mem).mono slice).mono_right (.head (by decide))))) pushed
        (List.forall_mem_singleton.mpr (((gap _ mem).mono top).mono_right (.head (by decide))))
  have tree : SetHeader e2 (u 11 + 128#64) t := set1.tree.copied (still _ (.head _))
    fun x mem => still x (node x mem)
  rw [Side] at side
  have order := place.1
  have edi : BitVec.setWidth 64 (BitVec.setWidth 32 flag) = flag := by
    rcases side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  x_call (leads_graft (t := t) (h := u 11 + 128#64) (x := a) (xs := xs) (ys := ys) cover.trees
    (place := by simp only [↓readPut, edi]; exact side)) with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have cell : Part (r 4 - 112#64, 8) (selectStack r) := by region
  have keepCell : Copy e2 fin (r 4 - 112#64) (r 4 - 112#64) 8 := by
    refine changes_copy linked (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr
      ⟨((slotsNode.mono (by region)).mono_right (.head (by decide))).symm, fun q mem => ?_⟩⟩)
    obtain ⟨b, inside, rfl⟩ : ∃ b ∈ (u 11 + 128#64) :: t.list, links b = q := List.mem_map.mp mem
    have mem : (b, 40) ∈ setParts (u 11 + 128#64) t.list := by
      rcases List.mem_cons.mp inside with rfl | mem
      · exact .head _
      · exact node b mem
    exact (((gap _ mem).mono cell).mono_right (.head (by decide))).symm
  have linked : Changes ((r 4 + 18446744073709551440#64 - 4096#64, 4104) ::
      (a :: (u 11 + 128#64) :: t.list).map links) mid1 fin :=
    (pushed.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        fun q mem => ⟨q, .tail _ mem, .refl⟩⟩))
  have code' := code.chain .findMostWork
  x_run code' 365
  refine leads_pause (known := fun e => Changes [(u 11 + 128#64 + 32#64, 8)] fin e ∧
    Frozen (user p) heap e) ⟨by region, same⟩ ?_
  clear code code' same
  rintro last ⟨counted, same⟩
  obtain ⟨joined, total, perm⟩ := set0.grown order place.2.1 place.2.2.1 grant stores value linked
    counted tree' order' lowTaken fun q mem => (gap q mem).mono low
  refine reached ⟨t', _, joined, perm.since first, ((first.parts
    (T := noteStack r ++ setParts (u 11 + 128#64) t.list) ?_).trans total (by simp)
      (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, by region⟩, fun q mem =>
        .inl ⟨q, .tail _ (.tail _ mem), .refl⟩⟩)).less (by decide), same, by x_fact, by x_keeps,
          by x_fact⟩
  exact List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩, List.forall_mem_singleton.mpr
    ⟨_, .tail _ (.head _), .refl⟩⟩

/-- The status with one more flag. -/
private theorem mark_value {x : Word} (small : x.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x ||| 64#32))) =
      x ||| 64#64 := by
  have : x < 4294967296#64 := small
  bv_decide

set_option maxRecDepth 65536 in
/-- The program marks the entry in R15. -/
theorem leads_noteEntry (host : Host p lib fs) (cover : TipCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456))
    (state : Selecting p H fs K V r m V' c heap) (room : ∃ k, H.room m (k + unmarked K V))
    (mem : e ∈ K.known) (clean : V'.status e &&& 96#64 = 0#64)
    (bad : ¬Usable K.tree V.active V.status e) (value : readLE heap (r 4 - 96#64) 8 = e)
    (u4 : u 4 = r 4 - 168#64) (u12 : u 12 = r 4 - 96#64) (u15 : u 15 = e) (u14 : u 14 = K.state)
    (failed : (u 13).setWidth 32 ≠ 0#32) (df : Forward u) :
    Leads p lib ⟨coreAMD64FindMostWorkBase + 396#64, u, g, heap, fs⟩
      (Reached (coreAMD64FindMostWorkBase + 365#64) fs
        (Noted p H fs K V r m V' e u heap)) := by
  have ⟨code, _⟩ := state.saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have entry := state.here.entries e mem
  have ⟨_, _, _, _, _, status, _⟩ := entry
  have shown : Shown (reads p) 8 (e, 152) := entry.shown
  have own : Owned (reads p) (writes p) 4 (e + 88#64, 4) := entry.own
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := state.here.fields
  have manager := state.here.manager
  have code' := code.chain .findMostWork
  x_run code' 328
  rw [ite_eq_right failed]
  x_run code'
  refine leads_pause (known := fun e1 => ∃ mid, Changes [(e + 88#64, 4)] heap mid ∧
    readLE mid (e + 88#64) 4 = V'.status e ||| 64#64 ∧
    Changes [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)] mid e1 ∧
    readLE e1 (r 4 - 144#64) 8 = K.manager ∧ readLE e1 (r 4 - 176#64) 8 = 4143515#64 ∧
    ChainCode p e1) ⟨Btcd.RiscV.storeLE 4 heap (e + 88#64)
      (BitVec.setWidth 64 (BitVec.setWidth 32 (V'.status e) ||| 64#32)), by region, ?_,
        changes_store (changes_store (fun _ _ => rfl) (by region) (.tail _ (.head _)) _)
          (by region) (.head _) _, by x_fact, by x_fact, code⟩ ?_
  · rw [read_four]
    exact mark_value (status ▸ four_lt heap (e + 88#64))
  clear code code'
  rintro e1 ⟨mid, stores, flag, pushes, saved11, ret, code⟩
  obtain ⟨here0, since0⟩ := state.here.marked stores flag mem
  obtain ⟨_, _, _, _, changed, entries⟩ := here0.below
  dsimp only at changed
  have slice : Part (e + 88#64, 4) (e, 152) :=
    .at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl)
  have writable : RV64.Span (writes p) (e + 88#64) 4 := own.write
  have same0 : Frozen (user p) heap mid := changes_frozen (p := user p) stores
    (List.forall_mem_singleton.mpr writable)
  have taken := here0.used (selectStack r) (.head _)
  have nodup : K.known.Nodup := state.here.beside.2.2.2.2.2.imp fun gap =>
    apart_ne gap (by decide) (by decide)
  have statusPart : ∃ s ∈ movingParts (selectStack r) K V', Part (e + 88#64, 4) s := by
    refine ⟨(e + 88#64, 4), ?_, .refl⟩
    simp only [movingParts, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr (.inr (.inr ⟨e, mem, rfl⟩)))
  have inner : ∀ q ∈ [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)], Part q (selectStack r) :=
    List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩
  -- What stays the same after steps on the stack.
  have facts (last : Memory) (quiet : Changes [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)] mid last) :
      SelectionAt (user p) H (selectStack r) K (V'.mark e V'.changed V'.changedKey) last ∧
        Since H [] [selectStack r, (e + 88#64, 4)] 0 heap last ∧ Frozen (user p) heap last ∧
          ∀ b : Word × Nat, Part b (selectStack r) → Apart (r 4 - 4456#64, 4288) b →
            Apart (r 4 - 144#64, 8) b → Copy heap last b.1 b.1 b.2 := by
    have since : Since H [] [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)] 0 mid last :=
      .changes quiet fun q mem => used_part taken (inner q mem)
    have one : RV64.Span (writes p) (r 4 - 4456#64) 4288 := by region
    have two : RV64.Span (writes p) (r 4 - 144#64) 8 := by region
    refine ⟨here0.quiet since inner, (since0.parts (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.head _), .refl⟩)).trans since (by simp) fun q mem =>
        .inl ⟨_, .head _, inner q mem⟩, same0.trans (changes_frozen (p := user p) quiet
          (List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩)),
            fun b part low cell => ?_⟩
    exact copy_trans (changes_copy quiet (List.forall_mem_cons.mpr
      ⟨low, List.forall_mem_singleton.mpr cell⟩)) (changes_copy stores
        (List.forall_mem_singleton.mpr (((entries e mem).mono part).mono_right slice).symm))
  obtain ⟨here1, _, same1, copies1⟩ := facts e1 pushes
  have value1 : readLE e1 (r 4 - 96#64) 8 = e := by
    have : Copy heap e1 (r 4 - 96#64) (r 4 - 96#64) 8 :=
      copies1 (r 4 - 96#64, 8) (by region) (by region) (by region)
    clear pushes
    x_fact
  have later (last : Memory)
      (step : Changes [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)] e1 last) :
      Changes [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)] mid last := pushes.trans step
  clear pushes
  have base : K.manager + 120#64 + 8#64 = K.manager + 128#64 := by rw [BitVec.add_assoc]; rfl
  have set1 : PointersAt (user p) H (K.manager + 120#64 + 8#64) V'.changed V'.changedKey e1 :=
    base ▸ here1.changed
  have low : Part (r 4 + 18446744073709551440#64 - 4152#64, 4160) (selectStack r) := by region
  have taken1 : H.Owned e1 (r 4 + 18446744073709551440#64 - 4152#64) 4160 :=
    used_part (here1.used (selectStack r) (.head _)) low
  have gap : ∀ q ∈ setParts (K.manager + 120#64 + 8#64) V'.changed.list,
      Apart (r 4 + 18446744073709551440#64 - 4152#64, 4160) q := by
    rw [base]
    exact fun q mem => (changed q mem).mono low
  x_call (leads_entryPlace (H := H) (t := V'.changed) (key := V'.changedKey) (k := e)) host
    code.index cover.trees with q e2 changes2 place
  replace saved11 : readLE e2 (r 4 - 144#64) 8 = K.manager := by x_fact
  replace changes2 : Changes [(r 4 - 4456#64, 4288), (r 4 - 144#64, 8)] e1 e2 :=
    changes2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have flagsPart : ∀ q ∈ [selectStack r, (e + 88#64, 4)],
      ∃ s ∈ movingParts (selectStack r) K V', Part q s := List.forall_mem_cons.mpr
    ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr statusPart⟩
  have code' := code.chain .findMostWork
  x_run code' 365 432
  refine leads_branch (fun none => ?_) fun some => ?_
  · obtain ⟨here2, first, same, copies⟩ := facts e2 (later e2 changes2)
    have known := (place.resolve_right fun other => other.2.1 none).2
    refine reached ⟨V'.changed, V'.changedKey, _, { state.toChoosing.noted first (by decide)
      flagsPart same here2 mem clean bad known (fun _ inside => inside)
      (fun y inside => .inl inside)
        with saved := state.saved.copied host same (copies (r 4 - 64#64, 72) (by region) (by region)
          (by region)) (copies (r 4 - 160#64, 16) (by region) (by region) (by region)) },
            by x_fact, by x_keeps, by x_fact,
              copies (r 4 - 104#64, 16) (by region) (by region) (by region)⟩
  · obtain ⟨q0, _, new, xs, ys, place⟩ := place.resolve_left fun other => some other.1
    have next (e3 : Memory) (w : Nat → Word) (g : Flags) {flag : Word}
        (step : Changes [(r 4 - 144#64, 8)] e2 e3) (code : ChainCode p e3)
        (held : readLE e3 (r 4 - 144#64) 4 = flag)
        (side : Side V'.changed (K.manager + 128#64) (q 2) flag xs ys e2)
        (w4 : w 4 = r 4 - 168#64) (w2 : w 2 = q 2) (w1 : w 1 = K.manager + 128#64)
        (w11 : w 11 = K.manager) (w15 : w 15 = e) (df : Forward w) (kept : Keeps saved w u) :
        Leads p lib ⟨coreAMD64FindMostWorkBase + 461#64, w, g, e3, fs⟩
          (Reached (coreAMD64FindMostWorkBase + 365#64) fs
            (Noted p H fs K V r m V' e u heap)) := by
      obtain ⟨here3, first, same, copies⟩ := facts e3 (later e3 (changes2.trans
        (step.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))))
      have nodes (x : Word) (mem : x ∈ V'.changed.list) : Copy e2 e3 x x 40 := changes_copy step
        (List.forall_mem_singleton.mpr ((changed (x, 40) (by simp [setParts, mem])).mono
          (by region)))
      have current := here3.changed
      dsimp only at current
      have left : ∃ k, H.room e3 (k + 1) := by
        obtain ⟨k, left⟩ := state.left room
        have one := unmarked_mark (D := V'.changed) (key := V'.changedKey) nodup mem clean
        exact ⟨k + unmarked K (V'.mark e V'.changed V'.changedKey), first.room _ (by
          rwa [Nat.add_zero, Nat.add_assoc, one])⟩
      have taken3 := here3.used (selectStack r) (.head _)
      refine (note_node host cover stack taken3 code current changed left (place.copied nodes)
        (side_copied side place.1 nodes) held w4 w2 w1 w15 (by rw [w11]) df).mono ?_
      rintro ⟨_, v, _, fin, _⟩ ⟨rfl, rfl, D, key', set, grown, last, same', v4, kept', df⟩
      dsimp only at set last same' v4 kept' df grown
      have noted : ∀ q ∈ noteStack r, Part q (selectStack r) :=
        List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩
      have away (b : Word × Nat) (part : Part b (selectStack r))
          (one : Apart (r 4 - 4280#64, 4112) b) (two : Apart (r 4 - 128#64, 24) b) :
          Copy e3 fin b.1 b.1 b.2 := last.copy (used_part taken3 part)
        (List.forall_mem_cons.mpr ⟨one, List.forall_mem_cons.mpr
          ⟨two, fun s mem => ((changed s mem).mono part).symm⟩⟩)
      have wide : Since H [] (selectStack r :: setParts (K.manager + 128#64) V'.changed.list) 1
          e3 fin := last.parts (List.forall_mem_append.mpr ⟨fun q mem =>
            ⟨_, .head _, noted q mem⟩, fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)
      have after := here3.noted wide .refl set grown
      have all : Since H [] (selectStack r :: (e + 88#64, 4) ::
          setParts (K.manager + 128#64) V'.changed.list) (0 + 1) heap fin :=
        (first.parts (T := selectStack r :: (e + 88#64, 4) ::
          setParts (K.manager + 128#64) V'.changed.list) fun q mem => ⟨q, by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
            tauto, .refl⟩).trans wide (by simp) (List.forall_mem_cons.mpr
              ⟨.inl ⟨_, .head _, .refl⟩, fun q mem => .inl ⟨q, .tail _ (.tail _ mem), .refl⟩⟩)
      obtain ⟨perm, a, nodes, new⟩ := grown
      refine ⟨rfl, rfl, D, key', _, { state.toChoosing.noted all (by decide) ?_ (same.trans same')
        after mem clean bad (perm.mem_iff.mpr (.head _))
          (fun k known => perm.mem_iff.mpr (.tail _ known)) (fun y mem => ?_) with
            saved := state.saved.copied host (same.trans same') (copy_trans
              (away (r 4 - 64#64, 72) (by region) (by region) (by region))
                (copies (r 4 - 64#64, 72) (by region) (by region) (by region)))
              (copy_trans (away (r 4 - 160#64, 16) (by region) (by region) (by region))
                (copies (r 4 - 160#64, 16) (by region) (by region) (by region))) }, v4,
          fun j inside => (kept' j inside).trans (kept j inside), df, copy_trans
              (away (r 4 - 104#64, 16) (by region) (by region) (by region))
                (copies (r 4 - 104#64, 16) (by region) (by region) (by region))⟩
      · refine List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_cons.mpr
          ⟨statusPart, fun q mem => ⟨q, ?_, .refl⟩⟩⟩
        simp only [movingParts, List.mem_cons, List.mem_append]
        exact .inr (.inr (.inr (.inl mem)))
      · rcases List.mem_cons.mp (nodes.mem_iff.mp mem) with rfl | mem
        · exact .inr (new.since first)
        · exact .inl mem
    obtain ⟨order, small, large, free⟩ := id place
    x_run code' 461 610
    x_run code' 461 619
    refine leads_pause (known := fun e3 => Changes [(r 4 - 144#64, 8)] e2 e3 ∧
      readLE e3 (r 4 - 144#64) 4 = 1#64 ∧ ChainCode p e3) ⟨by region, by x_fact; rfl, code⟩ ?_
    clear code code'
    rintro e3 ⟨step, held, code⟩
    have member (w : Nat → Word) (g : Flags) (inside : q 2 ∈ V'.changed.list) (flag : Word)
        (value : (if e.toNat < (V'.changedKey (q 2)).toNat then 1#64 else 0#64) = flag)
        (side : Side V'.changed (K.manager + 128#64) (q 2) flag xs ys e2)
        (w4 : w 4 = r 4 - 168#64) (w2 : w 2 = q 2) (w1 : w 1 = K.manager + 128#64)
        (w11 : w 11 = K.manager) (w15 : w 15 = e) (df : Forward w) (kept : Keeps saved w u) :
        Leads p lib ⟨coreAMD64FindMostWorkBase + 619#64, w, g, e3, fs⟩
          (Reached (coreAMD64FindMostWorkBase + 365#64) fs
            (Noted p H fs K V r m V' e u heap)) := by
      have here3 := (facts e3 (later e3 (changes2.trans (step.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))))).1.changed
      have own : Owned (reads p) (writes p) 8 (q 2, 40) := here3.own _ inside
      have name := here3.holds _ inside
      dsimp only at name
      have code' := code.chain .findMostWork
      x_run code' 461
      split_ifs at value code ⊢
      all_goals
        subst value
        refine next _ _ _ (step.trans (by region)) code (by x_fact; rfl) side (by x_fact)
          (by x_fact)
          (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
    rcases free with ⟨leaf, top⟩ | ⟨head, free⟩ | ⟨last, free⟩
    · rw [ite_eq_left top.symm]
      exact next _ _ _ step code held (.inl ⟨rfl, .inl ⟨leaf, top⟩⟩) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
    · have mine := List.mem_of_mem_head? head
      have inside : q 2 ∈ V'.changed.list := by simp [order, mine]
      have other : K.manager + 128#64 ≠ q 2 := apart_ne ((List.pairwise_cons.mp
        here1.changed.apart).1 (q 2, 40) (List.mem_map_of_mem inside)) (by decide) (by decide)
      rw [ite_eq_right other]
      exact member _ _ inside _ (ite_eq_left (large _ mine)) (.inl ⟨rfl, .inr ⟨head, free⟩⟩)
        (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
    · have mine := List.mem_of_getLast? last
      have inside : q 2 ∈ V'.changed.list := by simp [order, mine]
      have other : K.manager + 128#64 ≠ q 2 := apart_ne ((List.pairwise_cons.mp
        here1.changed.apart).1 (q 2, 40) (List.mem_map_of_mem inside)) (by decide) (by decide)
      rw [ite_eq_right other]
      exact member _ _ inside _ (ite_eq_right (small _ mine).not_gt) (.inr ⟨rfl, last, free⟩)
        (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)

end BtcLean.Impl.ISA.X86.Chain
