import BtcLean.Impl.ISA.RV64.Chain.SetGrow
import BtcLean.Impl.ISA.X86.Chain.SetProbe

/-!
  # The code that adds a node to a set in Core on x86-64

  Checked claims:
  * `leads_add`: the function makes a node with the outpoint, adds it to the tree and
    counts it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding InsertSaved InsertSite InsertRegs SetCover Walking Host
  leads_graft leads_new leads_pause insertRanges Descended
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 m mid heap fin : Memory}
  {r u : Nat → Word} {fs h x y : Word} {t t' : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {g : Flags} {post : State → Prop} {xs ys : List Word}

/-- The ranges that the insertion may change. -/
abbrev insertRanges (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  t.list.map (·, 72) ++ [(h, 40), (r 4 - 4184#64, 4184)]

/-- A grant may change fewer bytes than stated. -/
theorem grant_parts {S : List (Word × Nat)} {out : Memory} {n : Nat} {a : Word}
    (grant : H.Grant R heap out n a) (wide : ∀ q ∈ R, ∃ s ∈ S, Part q s) :
    H.Grant S heap out n a :=
  { grant with kept := fun x taken off => grant.kept x taken (outside_iff.mpr fun q mem hit => by
      obtain ⟨s, inside, part⟩ := wide q mem
      exact outside_iff.mp off s inside (part x hit)) }

/-- One more word of a copy. -/
theorem copy_more {a b : Word} {n w : Nat} (copy : Copy m heap a b n) (small : w ≤ 8)
    (same : readLE heap (a + BitVec.ofNat 64 n) w = readLE m (b + BitVec.ofNat 64 n) w) :
    Copy m heap a b (n + w) := fun i lt => by
  by_cases less : i < n
  · exact copy i less
  · have one := readLE_byte heap (a + BitVec.ofNat 64 n) (w := w) (i := i - n) small (by omega)
    have two := readLE_byte m (b + BitVec.ofNat 64 n) (w := w) (i := i - n) small (by omega)
    rw [same, two, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (Nat.not_lt.mp less)] at one
    exact one.symm

set_option maxRecDepth 65536 in
/-- The new node is added. -/
theorem leads_add (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m) (walk : Walking p H fs h t key k r m1 m u heap)
    (split : Split t key k xs [] ys) (strict : ∀ y ∈ xs, keyOf (key y) < keyOf k)
    (side : Side t h (u 15) (u 12) xs ys heap)
    (next : ∀ w g fin, InsertSaved p fs r m fin → InsertRegs h r w → (w 0).setWidth 8 = 1#8 →
      Since H [] (insertRanges h t r) 1 m fin → Inserted (user p) H h t key k m1 fin →
      Leads p lib ⟨coreAMD64SetInsertBase + 216#64, w, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetInsertBase + 275#64, u, g, heap, fs⟩ post := by
  have walk' := walk
  obtain ⟨saved, ⟨u4, u5, u13, u14, df⟩, step, later, set, holds⟩ := walk'
  have code := saved.code
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have site' := site
  obtain ⟨link, _, stack, top, stackTaken, headerIs, before, _, gap, given, _, room⟩ := site'
  subst headerIs
  have shown : Shown (reads p) 4 (r 6, 36) := given.shown
  have fixed : Fixed (writes p) (r 6, 36) := given.fixed
  have stackNow := step.owned (before.owned stackTaken)
  have low : Part (r 4 - 4176#64, 4104) (r 4 - 4184#64, 4192) := by region
  have ret : Part (r 4 - 80#64, 8) (r 4 - 4184#64, 4192) := by region
  have code' := code .setInsert
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
    readLE e (r 4 - 80#64) 8 = 8520477#64 ∧ Linked p CoreBlockAMD64.image e)
    ⟨by region, by x_fact, code⟩ ?_
  clear code code'
  rintro mid ⟨stores0, back, code⟩
  have same0 : Later (user p) heap mid :=
    changes_frozen (p := user p) stores0 (by simpa using by region)
  have first : Since H [] [(r 4 - 80#64, 8)] 0 heap mid :=
    .changes stores0 (by simpa using taken_part stackNow ret)
  have mine : H.Owned heap (r 7 + 8#64) 40 := step.owned (before.owned set.taken)
  have set0 : SetAt (user p) H (r 7 + 8#64) t key m1 mid := set.since mine first
    (by simpa using taken_part stackTaken ret) (by simpa using gap.mono ret)
  have taken : H.Owned mid (r 4 - 4176#64) 4104 := first.owned (taken_part stackNow low)
  have holds0 : Holds (r 6) k mid := holds.copied (fixed_copy same0 given.fixed)
  x_heap (leads_new (n := 72) cover.heaps (room := by
    obtain ⟨k, room⟩ := room
    rw [units_one (by decide)]
    exact ⟨k, first.room _ (step.room _ room)⟩)) with q out same1 kept1 grant
  have holds1 : Holds (r 6) k out := holds0.copied (fixed_copy same1 given.fixed)
  obtain ⟨x, q0⟩ : ∃ x, q 0 = x := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (x, 72) := granted_own (p := user p) grant
  have grant := grant_parts grant (S := [(r 4 - 4176#64, 4104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have clearNew : Apart (r 4 - 4184#64, 4192) (x, 72) :=
    ((unused_grant grant).apart (first.owned stackNow)).symm
  have code' := code .setInsert
  x_run code'
  refine leads_pause (known := fun e => ∃ mid1, Changes [(x + 32#64, 36)] out mid1 ∧
    Copy out mid1 (x + 32#64) (r 6) 36 ∧ Changes [(r 4 - 80#64, 8)] mid1 e ∧
    readLE e (r 4 - 80#64) 8 = 8520521#64 ∧ Linked p CoreBlockAMD64.image e ∧
    Later (user p) heap e)
    ⟨_, by region, ?_, changes_store (fun _ _ => rfl) (by region) (.head _) _, by x_fact, code,
      same0⟩ ?_
  · clear next
    refine copy_more (n := 32) (w := 4) (copy_more (n := 24) (w := 8) (copy_more (n := 16) (w := 8)
      (copy_more (n := 8) (w := 8) (copy_more (n := 0) (w := 8) copy_zero (by decide) ?_)
        (by decide) ?_) (by decide) ?_) (by decide) ?_) (by decide) ?_
    · x_fact
    · x_fact
    · x_fact
    · x_fact
    · x_fact
      rw [BitVec.ushiftRight_zero, clip_four]
  clear code code' same0
  rintro e ⟨mid1, stores, copied, pushed, ret2, code, same⟩
  have since : Since H [] [(r 4 - 4176#64, 4104)] 1 mid out := .grant grant
  have old {y : Word} (mem : y ∈ t.list) : Apart (x, 72) (y, 72) :=
    (unused_grant grant).apart (H.inside mid y 72 (set0.live y mem))
  have mine0 : H.Owned mid (r 7 + 8#64) 40 := first.owned mine
  have apartHeader : Apart (x, 72) (r 7 + 8#64, 40) := (unused_grant grant).apart mine0
  have slice : Part (x + 32#64, 36) (x, 72) := by region
  have nodes (y : Word) (mem : y ∈ t.list) : Copy mid e y y 72 := fun i lt => by
    have clear := set.gap stackTaken mem
    have one := since.copy (H.inside mid y 72 (set0.live y mem))
      (by simpa using clear.mono low) i lt
    have two := changes_copy stores (by simpa using (old mem).mono slice) i lt
    have three := changes_copy pushed (by simpa using clear.mono ret) i lt
    exact three.trans (two.trans one)
  have header : Copy mid e (r 7 + 8#64) (r 7 + 8#64) 40 := fun i lt => by
    have one := since.copy mine0 (by simpa using gap.mono low) i lt
    have two := changes_copy stores (by simpa using apartHeader.mono slice) i lt
    have three := changes_copy pushed (by simpa using gap.mono ret) i lt
    exact three.trans (two.trans one)
  have before0 (y : Word) (mem : y ∈ t.list) : Copy heap mid y y 72 :=
    changes_copy stores0 (by simpa using (set.gap stackTaken mem).mono ret)
  have tree : SetHeader e (r 7 + 8#64) t := set0.tree.copied (fun i lt => header i (by omega))
    fun y mem i lt => nodes y mem i (by omega)
  have headerOwn : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := set.object
  have movable (w : Nat → Word) (w4 : w 4 = r 4 - 80#64) :
      Movable (user p) (w 4 - 4096#64, 4104) (x :: (r 7 + 8#64) :: t.list) := by
    rw [w4]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by region, by region, fun y mem => by
        have : Owned (reads p) (writes p) 8 (y, 72) := set.own y mem
        region⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by region, by region, fun y mem => by
        have : Owned (reads p) (writes p) 8 (y, 72) := set.own y mem
        have := set.gap stackTaken mem
        region⟩
    · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨apartHeader.mono_right (.head (by decide)) |>.mono (.head (by decide)), fun y mem =>
        ((old mem).mono (.head (by decide))).mono_right (.head (by decide))⟩, fun y mem =>
        ((set.gap set.taken mem).mono (.head (by decide))).mono_right (.head (by decide)),
        set.apart.imp fun apart => (apart.mono (.head (by decide))).mono_right (.head (by decide))⟩
  have place : Side t (r 7 + 8#64) (u 15) (u 12) xs ys e :=
    (side.copied split before0).copied split nodes
  have flag : ((u 12).setWidth 32).setWidth 64 = u 12 := by
    rcases side with ⟨one, _⟩ | ⟨zero, _⟩
    · rw [one]
      rfl
    · rw [zero]
      rfl
  x_call (leads_graft (x := x) (h := r 7 + 8#64) (t := t) (xs := xs) (ys := ys) cover.trees
    (own := movable _ (by x_fact)) (tree := tree) (order := by simpa using split.order)
    (nonzero := grant.nonzero) (place := by simp only [↓readPut, flag]; exact place))
    with w fin links ⟨t', tree', order⟩
  have code' := code .setInsert
  x_run code' 216
  refine leads_pause (known := fun e => Changes [(r 7 + 8#64 + 32#64, 8)] fin e ∧
    Later (user p) heap e) ⟨by region, same⟩ ?_
  clear code code' same
  rintro e' ⟨counted, same⟩
  have linked : Changes ((r 4 - 4176#64, 4104) :: List.map RV64.Chain.links
      (x :: (r 7 + 8#64) :: t.list)) mid1 fin := by
    refine (pushed.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (links.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        fun q mem => ⟨q, .tail _ mem, .refl⟩⟩))
  obtain ⟨inserted, total⟩ := set_grown (s := r 4 - 4176#64) (w := 4104) set0 split strict grant
    stores (Holds.moved holds1 copied) linked counted tree' order
    (taken_part stackTaken low) taken mine0
    fun b new => ((new.since first).since step).since before
  have frame : Part (r 4 - 64#64, 72) (r 4 - 4184#64, 4192) := by region
  have copy : Copy heap e' (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine copy_trans (total.copy (first.owned (taken_part stackNow frame)) fun q mem => ?_)
      (changes_copy stores0 (by simpa using by region))
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨y, mem, rfl⟩ | rfl | rfl
    · exact ((set.gap stackTaken mem).mono frame).symm
    · exact (gap.mono frame).symm
    · region
  have wide : Since H [] (insertRanges (r 7 + 8#64) t r) 1 mid e' := total.parts fun q mem => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with mem | rfl | rfl
    · exact ⟨q, by simp [insertRanges, mem], .refl⟩
    · exact ⟨_, by simp [insertRanges], .refl⟩
    · exact ⟨(r 4 - 4184#64, 4184), by simp [insertRanges], by region⟩
  have start : Since H [] (insertRanges (r 7 + 8#64) t r) 0 m heap :=
    step.parts fun q mem => ⟨q, by simp_all [insertRanges], .refl⟩
  have pushed : Since H [] (insertRanges (r 7 + 8#64) t r) 0 heap mid :=
    first.parts (List.forall_mem_singleton.mpr
      ⟨(r 4 - 4184#64, 4184), by simp [insertRanges], by region⟩)
  refine next _ _ e' (saved.copied host same copy) ?_ (by x_fact; rfl) ?_ inserted
  · constructor <;> x_fact
  · exact ((start.before pushed fun q mem => ⟨q, mem, .refl⟩).before wide
      fun q mem => ⟨q, mem, .refl⟩).less (by decide)

end BtcLean.Impl.ISA.X86.Chain
