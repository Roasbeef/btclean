import BtcLean.Impl.ISA.RV64.Chain.EntryPlace
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Grown
import BtcLean.Impl.ISA.RV64.Chain.IndexSet
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting

/-!
  # The mark on an entry above a failed block in Core on RV64

  Checked claims:
  * `leads_noteEntry`: the program sets the flag for a failed ancestor, and it adds the entry to
    the set of changed entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell e : Word} {K : ChainPlace}
  {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {c : Nat}

/-- The registers that the program keeps. -/
local notation "calm" => [2, 3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26]

/-- The state after the mark on the entry `e`. -/
def Noted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (K : ChainPlace)
    (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (e : Word) (u : Nat → Word)
    (heap : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ D key c, Selecting p lib H cell K V r m (V'.mark e D key) c fin ∧ Keeps calm v u ∧
    Copy heap fin (r 2 - 168#64) (r 2 - 168#64) 16

/-- The status with one more flag. -/
private theorem mark_value {x : Word} (small : x.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.signExtend 64 (BitVec.setWidth 32 x) ||| 64#64)) = x ||| 64#64 := by
  have : x < 4294967296#64 := small
  bv_decide

/-- The stack that the program and the library use for the new node. -/
private abbrev noteStack (r : Nat → Word) : Word × Nat := (r 2 - 4304#64, 4120)

set_option maxRecDepth 65536 in
/-- The program makes a node for the entry in S6 and links it. -/
private theorem note_node {h y : Word} {t : Shape} {key : Word → Word} {xs ys : List Word}
    (cover : TipCover p lib H) (stack : Owned p.readable p.writable 16 (selectStack r))
    (taken : H.Owned heap (selectStack r).1 (selectStack r).2) (host : Host p lib cell heap)
    (code : ChainCode p heap) (set : PointersAt p H h t key heap)
    (gap : ∀ q ∈ setParts h t.list, Apart (selectStack r) q) (room : ∃ k, H.room heap (k + 1))
    (place : Place t h key e y xs ys heap)
    (side : Side t h y (u 27) xs ys heap) (u2 : u 2 = r 2 - 208#64) (u12 : u 12 = y)
    (u13 : u 13 = h) (u22 : u 22 = e) (u21 : u 21 + 128#64 = h) :
    Leads p lib ⟨coreRV64FindMostWorkBase + 396#64, u, heap⟩
      (Reached (coreRV64FindMostWorkBase + 328#64) fun v fin => ∃ D key',
        PointersAt p H h D key' fin ∧ Extended H heap t key e D key' ∧
          Since H [] (noteStack r :: setParts h t.list) 1 heap fin ∧ Frozen p heap fin ∧
            Keeps calm v u) := by
  subst u21
  have keep := host.keep
  have own := set.object
  have pair : Part (r 2 - 200#64, 16) (selectStack r) := by region
  have low : Part (r 2 - 208#64 - 4096#64, 4096) (selectStack r) := by region
  have code' := code.chain .findMostWork
  have start : Later p heap heap := .refl
  rv_run code'
  refine leads_pause (known := fun e1 => Changes [(r 2 - 200#64, 16)] heap e1 ∧
    readLE e1 (r 2 + 18446744073709551424#64) 8 = y ∧
    readLE e1 (r 2 + 18446744073709551416#64) 8 = u 21 + 128#64 ∧ Host p lib cell e1 ∧
    ChainCode p e1 ∧ Later p heap e1)
    ⟨by region, by rv_fact, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  rintro e1 ⟨stores1, s12, s13, host, code, same1⟩
  have since1 : Since H [] [(r 2 - 200#64, 16)] 0 heap e1 :=
    .changes stores1 (List.forall_mem_singleton.mpr (used_part taken pair))
  have set1 := set.since since1 (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono pair)
  have taken1 := since1.owned taken
  have lowTaken : H.Owned e1 (r 2 - 208#64 - 4096#64) 4096 := used_part taken1 low
  have copies1 (x : Word) (mem : x ∈ t.list) : Copy heap e1 x x 40 :=
    changes_copy stores1 (List.forall_mem_singleton.mpr ((gap _ (node_part mem)).mono pair))
  rv_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room.imp fun _ all => since1.room _ all)) with q out same2 kept2 grant
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have fresh := unused_grant grant
  have ownNode := granted_own grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have later : Later p heap out := same1
  have step : Since H [] [(r 2 - 208#64 - 4096#64, 4096)] 1 e1 out := .grant grant
  have s12' : readLE out (r 2 + 18446744073709551424#64) 8 = y := by
    have : Copy e1 out (r 2 - 200#64) (r 2 - 200#64) 16 := step.copy (used_part taken1 pair)
      (List.forall_mem_singleton.mpr (by region))
    rv_fact
  have s13' : readLE out (r 2 + 18446744073709551416#64) 8 = u 21 + 128#64 := by
    have : Copy e1 out (r 2 - 200#64) (r 2 - 200#64) 16 := step.copy (used_part taken1 pair)
      (List.forall_mem_singleton.mpr (by region))
    rv_fact
  have code' := code.chain .findMostWork
  rv_run code'
  refine leads_pause (known := fun e2 => Changes [(a + 32#64, 8)] out e2 ∧
    readLE e2 (a + 32#64) 8 = e ∧ Host p lib cell e2 ∧ ChainCode p e2 ∧ Later p heap e2)
    ⟨by region, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, value2, host, code, same⟩
  have stackTaken := step.owned lowTaken
  have low2 (q : Word × Nat) (mem : q ∈ setParts (u 21 + 128#64) t.list) :
      Apart (r 2 - 208#64 - 4096#64, 4096) q := (gap q mem).mono low
  have set2 : PointersAt p H (u 21 + 128#64) t key out :=
    set1.since step (List.forall_mem_singleton.mpr low2)
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (u 21 + 128#64) t.list := by
    simp [setParts, mem]
  have away (q : Word × Nat) (mem : q ∈ setParts (u 21 + 128#64) t.list) : Apart (a, 40) q :=
    fresh.apart (set1.used q mem)
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy heap mid x x 40 :=
    copy_trans (copy_keep (step.copy (set1.used _ (node x mem)) (List.forall_mem_singleton.mpr
      (low2 _ (node x mem)))) stores (List.forall_mem_singleton.mpr
        ((away _ (node x mem)).mono slice))) (copies1 x mem)
  have side := side_copied side place.1 nodes
  have movable : Movable p (r 2 - 208#64 - 4096#64, 4096) (a :: (u 21 + 128#64) :: t.list) := by
    refine movable_cons (set1.movable low2) (by region)
      ((fresh.apart lowTaken).symm.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (u 21 + 128#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have tree : SetHeader mid (u 21 + 128#64) t := set2.tree.copied
    (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (.head _)).mono slice).mono_right (.head (by decide)))))
    fun x mem => changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (node x mem)).mono slice).mono_right (.head (by decide))))
  rw [Side] at side
  have order := place.1
  rv_call (leads_graft (t := t) (h := u 21 + 128#64) (x := a) (xs := xs) (ys := ys) cover.trees)
    with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have code' := code.chain .findMostWork
  rv_run code' 328
  refine leads_pause (known := fun e3 => Changes [(u 21 + 128#64 + 32#64, 8)] fin e3 ∧
    Later p heap e3) ⟨by region, by assumption⟩ ?_
  rintro e3 ⟨counted, same⟩
  obtain ⟨joined, total, perm⟩ := set1.grown order place.2.1 place.2.2.1 grant stores value2 linked
    counted tree' order' lowTaken low2
  refine reached ⟨t', _, joined, perm.since since1, (since1.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, by region⟩)).trans total (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, .head _, by region⟩, fun q mem => .inl ⟨q, .tail _ mem, .refl⟩⟩), same, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The program marks the entry in S6. -/
theorem leads_noteEntry (cover : TipCover p lib H)
    (stack : Owned p.readable p.writable 16 (selectStack r))
    (state : Selecting p lib H cell K V r m V' c heap)
    (room : ∃ k, H.room m (k + unmarked K V)) (mem : e ∈ K.known)
    (clean : V'.status e &&& 96#64 = 0#64) (bad : ¬Usable K.tree V.active V.status e)
    (value : readLE heap (r 2 - 160#64) 8 = e) (u2 : u 2 = r 2 - 208#64) (u9 : u 9 = r 2 - 160#64)
    (u22 : u 22 = e) (u26 : u 26 = K.state) :
    Leads p lib ⟨coreRV64FindMostWorkBase + 350#64, u, heap⟩
      (Reached (coreRV64FindMostWorkBase + 328#64)
        (Noted p lib H cell K V r m V' e u heap)) := by
  have ⟨host, code, _⟩ := state.saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨shown, own, _, _, _, status, _⟩ := state.here.entries e mem
  have fields := state.here.fields
  have manager := state.here.manager
  have code' := code.chain .findMostWork
  have start : Later p heap heap := .refl
  rv_run code'
  refine leads_pause (known := fun e1 => Changes [(e + 88#64, 4)] heap e1 ∧
    readLE e1 (e + 88#64) 4 = V'.status e ||| 64#64 ∧ Later p heap e1 ∧ Host p lib cell e1 ∧
      ChainCode p e1) ⟨by region, ?_, by assumption, by assumption, by assumption⟩ ?_
  · rw [read_four]
    have small := status ▸ four_lt heap (e + 88#64)
    exact mark_value small
  rintro e1 ⟨stores1, flag, same1, host, code⟩
  obtain ⟨here1, since1⟩ := state.here.marked stores1 flag mem
  obtain ⟨_, _, _, tips, changed, entries⟩ := here1.below
  dsimp only at changed
  have low : Part (r 2 - 208#64 - 4160#64, 4160) (selectStack r) := by region
  have taken := here1.used (selectStack r) (.head _)
  have lowTaken : H.Owned e1 (r 2 - 208#64 - 4160#64) 4160 := used_part taken low
  have slot1 : Part (r 2 - 160#64, 8) (selectStack r) := by region
  have value1 : readLE e1 (r 2 - 160#64) 8 = e := by
    have := changes_copy stores1 (List.forall_mem_singleton.mpr
      (((entries e mem).mono slot1).mono_right
        (.at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl))).symm)
    rv_fact
  replace value1 : readLE e1 (r 2 + 18446744073709551456#64) 8 = e := by rv_fact
  have object := here1.changed.object
  have base : K.manager + 120#64 + 8#64 = K.manager + 128#64 := by rw [BitVec.add_assoc]; rfl
  have set1 : PointersAt p H (K.manager + 120#64 + 8#64) V'.changed V'.changedKey e1 :=
    base ▸ here1.changed
  have gap : ∀ q ∈ setParts (K.manager + 120#64 + 8#64) V'.changed.list,
      Apart (r 2 - 208#64 - 4160#64, 4160) q := base ▸ fun q mem => (changed q mem).mono low
  rv_call (leads_entryPlace (H := H) (t := V'.changed) (key := V'.changedKey) (k := e)) host
    code.index cover.trees with q e2 changes2 place
  have code' := code.chain .findMostWork
  rv_run code' 328 394
  refine leads_pause (known := fun e3 => Changes [(r 2 - 136#64, 16)] e2 e3 ∧
    Host p lib cell e3 ∧ ChainCode p e3 ∧ Later p heap e3)
    ⟨by region, by assumption, by assumption, by assumption⟩ ?_
  rintro e3 ⟨stores3, host, code, firstSame⟩
  have pair : Part (r 2 - 136#64, 16) (selectStack r) := by region
  have quiet3 : Changes [selectStack r] e1 e3 :=
    (changes2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)).trans
      (stores3.parts (List.forall_mem_singleton.mpr ⟨_, .head _, pair⟩))
  have since3 : Since H [] [selectStack r] 0 e1 e3 :=
    .changes quiet3 (List.forall_mem_singleton.mpr taken)
  have here3 := here1.quiet since3 (List.forall_mem_singleton.mpr .refl)
  have frame3 : Copy e1 e3 (r 2 - 120#64) (r 2 - 120#64) 120 :=
    copy_keep (changes_copy changes2 (List.forall_mem_singleton.mpr (by region))) stores3
      (List.forall_mem_singleton.mpr (by region))
  have slots3 : Copy e1 e3 (r 2 - 168#64) (r 2 - 168#64) 16 :=
    copy_keep (changes_copy changes2 (List.forall_mem_singleton.mpr (by region))) stores3
      (List.forall_mem_singleton.mpr (by region))
  have code' := code.chain .findMostWork
  have statusPart : ∃ s ∈ movingParts (selectStack r) K V', Part (e + 88#64, 4) s := by
    refine ⟨(e + 88#64, 4), ?_, .refl⟩
    simp only [movingParts, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr (.inr (.inr ⟨e, mem, rfl⟩)))
  have first : Since H [] [selectStack r, (e + 88#64, 4)] 0 heap e3 :=
    (since1.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩)).trans since3
      (by simp) (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  have statusAway (s : Word × Nat) (part : Part s (selectStack r)) :
      Copy heap e1 s.1 s.1 s.2 := changes_copy stores1 (List.forall_mem_singleton.mpr
    ((((entries e mem).mono part).mono_right
      (.at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl))).symm))
  have frame : Copy heap e3 (r 2 - 120#64) (r 2 - 120#64) 120 :=
    copy_trans frame3 (statusAway (r 2 - 120#64, 120) (by region))
  have slots : Copy heap e3 (r 2 - 168#64) (r 2 - 168#64) 16 :=
    copy_trans slots3 (statusAway (r 2 - 168#64, 16) (by region))
  have nodes (x : Word) (mem : x ∈ V'.changed.list) : Copy e2 e3 x x 40 := changes_copy stores3
    (List.forall_mem_singleton.mpr ((changed (x, 40) (by simp [setParts, mem])).mono pair))
  have nodup : K.known.Nodup := state.here.beside.2.2.2.2.2.imp fun gap =>
    apart_ne gap (by decide) (by decide)
  rcases place with ⟨none, known⟩ | ⟨q10, some, new, xs, ys, place⟩
  · rw [ite_eq_left none]
    exact reached ⟨V'.changed, V'.changedKey, _, state.noted first (by decide)
      (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr statusPart⟩)
      firstSame frame here3 mem clean bad known
      (fun _ inside => inside) fun y inside => .inl inside, by rv_keeps, slots⟩
  · rw [ite_eq_right some]
    rw [base] at place
    have := q10
    have place := place.copied nodes
    obtain ⟨order, small, large, free⟩ := id place
    have next (w : Nat → Word) {flag : Word}
        (side : Side V'.changed (K.manager + 128#64) (q 11) flag xs ys e3) (w27 : w 27 = flag)
        (w2 : w 2 = r 2 - 208#64) (w12 : w 12 = q 11) (w13 : w 13 = K.manager + 128#64)
        (w21 : w 21 = K.manager) (w22 : w 22 = e) (kept : Keeps calm w u) :
        Leads p lib ⟨coreRV64FindMostWorkBase + 396#64, w, e3⟩
          (Reached (coreRV64FindMostWorkBase + 328#64)
            (Noted p lib H cell K V r m V' e u heap)) := by
      have current := here3.changed
      dsimp only at current
      have left : ∃ k, H.room e3 (k + 1) := by
        obtain ⟨k, left⟩ := state.left room
        have one := unmarked_mark (D := V'.changed) (key := V'.changedKey) nodup mem clean
        exact ⟨k + unmarked K (V'.mark e V'.changed V'.changedKey), first.room _ (by
          rwa [Nat.add_zero, Nat.add_assoc, one])⟩
      refine (note_node cover stack (since3.owned taken) host code current changed left place
        (w27.symm ▸ side) w2 w12 w13 w22 (by rw [w21])).mono ?_
      rintro v ⟨at_, D, key', set, grown, last, same, kept'⟩
      have noted : Part (noteStack r) (selectStack r) := by region
      have away (q : Word × Nat) (part : Part q (selectStack r)) (off : Apart (noteStack r) q) :
          Copy e3 v.mem q.1 q.1 q.2 := last.copy (used_part (since3.owned taken) part)
        (List.forall_mem_cons.mpr ⟨off, fun s mem => ((changed s mem).mono part).symm⟩)
      have after := here3.noted last noted set grown
      have all : Since H [] (selectStack r :: (e + 88#64, 4) ::
          setParts (K.manager + 128#64) V'.changed.list) (0 + 1) heap v.mem :=
        (first.parts (T := selectStack r :: (e + 88#64, 4) ::
          setParts (K.manager + 128#64) V'.changed.list) fun q mem => ⟨q, by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
            tauto, .refl⟩).trans last (by simp) (List.forall_mem_cons.mpr
              ⟨.inl ⟨_, .head _, noted⟩, fun q mem => .inl ⟨q, .tail _ (.tail _ mem), .refl⟩⟩)
      obtain ⟨perm, a, nodes, new⟩ := grown
      refine ⟨at_, D, key', _, state.noted all (by decide) ?_ (firstSame.trans same) (copy_trans
        (away (r 2 - 120#64, 120) (by region) (by region)) frame) after mem clean bad
        (perm.mem_iff.mpr (.head _)) (fun k known => perm.mem_iff.mpr (.tail _ known))
        (fun y mem => ?_), fun j inside => (kept' j inside).trans (kept j inside),
        copy_trans (away (r 2 - 168#64, 16) (by region) (by region)) slots⟩
      · refine List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_cons.mpr
          ⟨statusPart, fun q mem => ⟨q, ?_, .refl⟩⟩⟩
        simp only [movingParts, List.mem_cons, List.mem_append]
        exact .inr (.inr (.inr (.inl mem)))
      · rcases List.mem_cons.mp (nodes.mem_iff.mp mem) with rfl | mem
        · exact .inr (new.since first)
        · exact .inl mem
    have member (inside : q 11 ∈ V'.changed.list) (flag : Word)
        (value : (if e.toNat < (V'.changedKey (q 11)).toNat then 1#64 else 0#64) = flag)
        (side : Side V'.changed (K.manager + 128#64) (q 11) flag xs ys e3) :
        Leads p lib ⟨coreRV64FindMostWorkBase + 484#64, Btcd.RiscV.put (Btcd.RiscV.put
          (Btcd.RiscV.put q 27 1#64) 13 (K.manager + 128#64)) 12 (q 11), e3⟩
          (Reached (coreRV64FindMostWorkBase + 328#64)
            (Noted p lib H cell K V r m V' e u heap)) := by
      have own := here3.changed.own _ inside
      have name := here3.changed.holds _ inside
      rv_run code' 396
      rw [value]
      exact next _ side (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_keeps)
    rcases free with ⟨leaf, top⟩ | ⟨head, free⟩ | ⟨last, free⟩
    · rv_run code' 396 480
      rv_run code' 396 480
      exact next _ (.inl ⟨rfl, .inl ⟨leaf, top⟩⟩) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · have mine := List.mem_of_mem_head? head
      have inside : q 11 ∈ V'.changed.list := by simp [order, mine]
      have other : K.manager + 128#64 ≠ q 11 := apart_ne ((List.pairwise_cons.mp
        here3.changed.apart).1 (q 11, 40) (List.mem_map_of_mem inside)) (by decide) (by decide)
      rv_run code' 484
      rv_run code' 484
      rw [ite_eq_right other]
      exact member inside _ (ite_eq_left (large _ mine)) (.inl ⟨rfl, .inr ⟨head, free⟩⟩)
    · have mine := List.mem_of_getLast? last
      have inside : q 11 ∈ V'.changed.list := by simp [order, mine]
      have other : K.manager + 128#64 ≠ q 11 := apart_ne ((List.pairwise_cons.mp
        here3.changed.apart).1 (q 11, 40) (List.mem_map_of_mem inside)) (by decide) (by decide)
      rv_run code' 484
      rv_run code' 484
      rw [ite_eq_right other]
      exact member inside _ (ite_eq_right (small _ mine).not_gt) (.inr ⟨rfl, last, free⟩)

end BtcLean.Impl.ISA.RV64.Chain
