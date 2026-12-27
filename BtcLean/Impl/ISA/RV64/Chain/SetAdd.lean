import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
  # The code that adds a node to a set in Core on RV64

  Checked claims:
  * `leads_add`: the function makes a node with the outpoint, adds it to the tree and
    counts it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap fin : Memory}
  {r u : Nat → Word} {cell h x y : Word} {t t' : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {post : State → Prop} {xs ys : List Word}

set_option maxRecDepth 65536 in
/-- The new node is added. -/
theorem leads_add (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m)
    (walk : Walking p lib H cell h t key k r m1 m u heap) (split : Split t key k xs [] ys)
    (strict : ∀ y ∈ xs, keyOf (key y) < keyOf k) (side : Side t h (u 22) (u 18) xs ys heap)
    (next : ∀ w fin, InsertSaved p lib cell r fin → InsertRegs cell h r w → w 14 = 1#64 →
      Since H [] (insertRanges h t r) 1 m fin → Inserted p H h t key k m1 fin →
      Leads p lib ⟨coreRV64SetInsertBase + 340#64, w, fin⟩ post) :
    Leads p lib ⟨coreRV64SetInsertBase + 246#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨saved, ⟨u2, u9, u19, u20, u21, kept⟩, step, later, set, holds⟩ := walk'
  have code := saved.code
  have code' := code .setInsert
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have site' := site
  obtain ⟨link, stack, stackTaken, headerIs, _, _, _, given, _, room⟩ := site'
  subst headerIs
  have later' : Later p heap heap := .refl
  have shown := given.shown
  have fixed := given.fixed
  rv_run code'
  rv_heap (leads_new (n := 72) cover.heaps (room := by
    rw [units_one (by decide)]
    exact step.left (by simpa using room))) with q out same keeps _
  have grant : H.Grant [(r 2 - 96#64 - 4096#64, 4096)] heap out 72 (q 10) := by assumption
  rw [show r 2 - 96#64 - 4096#64 = r 2 - 4192#64 by rw [BitVec.sub_sub]; rfl] at grant
  obtain ⟨x, q10⟩ : ∃ x, q 10 = x := ⟨_, rfl⟩
  rw [q10] at grant
  have own := granted_own grant
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(x + 32#64, 36)] out mid ∧
    Copy out mid (x + 32#64) (r 11) 36 ∧ Later p m mid ∧ Later p heap mid) ⟨by region, ?_, by assumption,
    by assumption⟩ ?_
  · clear next
    refine copy_four (n := 32) (copy_four (n := 28) (copy_four (n := 24) (copy_four (n := 20)
      (copy_four (n := 16) (copy_four (n := 12) (copy_four (n := 8) (copy_four (n := 4)
      (copy_four (n := 0) copy_zero ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    all_goals
      rv_fact
      exact low_signed _ _
  rintro mid ⟨stores, copied, later, later'⟩
  have write := own.write
  have fill : Frozen p out mid := changes_frozen stores (by simpa using by region)
  have since : Since H [] [(r 2 - 4192#64, 4096)] 1 heap out := .grant grant
  have old {y : Word} (mem : y ∈ t.list) : Apart (x, 72) (y, 72) :=
    (unused_grant grant).apart (H.inside heap y 72 (set.live y mem))
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4192#64, 4192) := by region
  have code := (saved.code.frozen same).frozen fill
  have code' := code .setInsert
  have host := (saved.host.frozen same).frozen fill
  have nodes (y : Word) (mem : y ∈ t.list) : Copy heap mid y y 72 := fun i lt => by
    have one := since.copy (H.inside heap y 72 (set.live y mem))
      (by simpa using (set.gap stackTaken mem).mono low) i lt
    have two := changes_copy stores (by simpa using (old mem).mono (by region)) i lt
    exact two.trans one
  have mine : H.Owned heap (r 10 + 8#64) 40 := step.owned (site.before.owned set.taken)
  have apartHeader : Apart (x, 72) (r 10 + 8#64, 40) := (unused_grant grant).apart mine
  have header : Copy heap mid (r 10 + 8#64) (r 10 + 8#64) 40 := fun i lt => by
    have one := since.copy mine (by simpa using site.gap.mono low) i lt
    have two := changes_copy stores (by simpa using apartHeader.mono (by region)) i lt
    exact two.trans one
  have tree : SetHeader mid (r 10 + 8#64) t := set.tree.copied (fun i lt => header i (by omega))
    fun y mem i lt => nodes y mem i (by omega)
  have headerOwn := set.object
  have headerGap := site.gap
  have clearNew : Apart (r 2 - 4192#64, 4192) (x, 72) :=
    ((unused_grant grant).apart (step.owned (site.before.owned stackTaken))).symm
  have movable (w : Nat → Word) (w2 : w 2 = r 2 - 96#64) :
      Movable p (w 2 - 4096#64, 4096) (x :: (r 10 + 8#64) :: t.list) := by
    rw [w2]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by region, by region, fun y mem => by have := set.own y mem; region⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by region, by region, fun y mem => by
        have := set.own y mem
        have := set.gap stackTaken mem
        region⟩
    · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨apartHeader.mono_right (.head (by decide)) |>.mono (.head (by decide)), fun y mem =>
        ((old mem).mono (.head (by decide))).mono_right (.head (by decide))⟩, fun y mem =>
        ((set.gap set.taken mem).mono (.head (by decide))).mono_right (.head (by decide)),
        set.apart.imp fun apart => (apart.mono (.head (by decide))).mono_right (.head (by decide))⟩
  have place (w : Nat → Word) (w10 : w 10 = u 18) (w12 : w 12 = u 22) :
      Side t (r 10 + 8#64) (w 12) (w 10) xs ys mid := by
    rw [w10, w12]
    exact side.copied split nodes
  rv_call (leads_graft (x := x) (h := r 10 + 8#64) (t := t) (xs := xs) (ys := ys)
    cover.trees
    (own := movable _ ?_) (tree := tree) (order := by simpa using split.order)
    (nonzero := grant.nonzero) (place := place _ ?_ ?_)) with w fin links ⟨t', tree', order⟩
  rv_run code' 340
  refine leads_pause (known := fun e => Changes [(r 10 + 8#64 + 32#64, 8)] fin e ∧
    Host p lib cell e ∧ Linked p CoreBlockRV64.image e ∧ Later p heap e)
    ⟨by region, by assumption, by assumption, by assumption⟩ ?_
  rintro e ⟨counted, host, code, later'⟩
  rw [show r 2 - 96#64 - 4096#64 = r 2 - 4192#64 by rw [BitVec.sub_sub]; rfl] at links
  obtain ⟨inserted, total⟩ := set_grown (s := r 2 - 4192#64) set split strict grant stores
    ((holds.copied (fixed_copy same fixed)).moved copied) links counted tree' order
    (taken_part stackTaken low) (taken_part (step.owned (site.before.owned stackTaken)) low) mine
    fun b new => (new.since step).since site.before
  have frame : Part (r 2 - 72#64, 72) (r 2 - 4192#64, 4192) := by region
  have stackNow := step.owned (site.before.owned stackTaken)
  have copy : Copy heap e (r 2 - 72#64) (r 2 - 72#64) 72 := total.copy
    (taken_part stackNow frame) fun q mem => by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨y, mem, rfl⟩ | rfl | rfl
      · exact ((set.gap stackTaken mem).mono frame).symm
      · exact (headerGap.mono frame).symm
      · region
  have fixedAll : Frozen p heap e := later'
  refine next _ e (saved.copied host code copy (fixed_copy fixedAll guardFixed)) ?_ ?_ ?_ inserted
  · constructor <;> rv_fact
  · rv_fact
  · refine ((step.parts fun q mem => ?_).before (total.parts fun q mem => ?_) fun q mem =>
      ⟨q, mem, .refl⟩).less (by decide)
    · exact ⟨q, by simp_all [insertRanges], .refl⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with mem | rfl | rfl
      · exact ⟨q, by simp [insertRanges, mem], .refl⟩
      · exact ⟨_, by simp [insertRanges], .refl⟩
      · exact ⟨(r 2 - 4192#64, 4192), by simp [insertRanges], low⟩

end BtcLean.Impl.ISA.RV64.Chain
