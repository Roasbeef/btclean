import BtcLean.Impl.ISA.RV64.Chain.MostWork.FailTip
import BtcLean.Impl.ISA.X86.Chain.MostWork.MarkPath
import BtcLean.Impl.ISA.X86.Chain.UintCompare

/-!
  # A candidate above a failed block in Core on x86-64

  Checked claims:
  * `leads_failTip`: the program removes the candidate, the entries down to the failed block and
    the failed block from the set of candidates.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Condemned KnownBlocks OnPath PathDown Usable
  changes_copy changes_frozen condemned unmarked)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs e z : Word}
  {K : ChainPlace} {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {g : Flags} {c : Nat}

/-- The state after the removal of the candidate `e`. -/
def FailedTip (p : Permissions) (H : Heap (UserData p)) (fs : Word) (K : ChainPlace)
    (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (e : Word)
    (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ W c, Selecting p H fs K V r m W c fin ∧ W.tips.list.Sublist V'.tips.list ∧
    (∀ y ∈ W.tips.list, V.key y ≠ e) ∧ v 4 = r 4 - 168#64 ∧ v 14 = K.state ∧ Forward v

set_option maxRecDepth 65536 in
/-- The program removes the candidate `e` in R15. The failed block is `z` in RBX. -/
theorem leads_failTip (host : Host p lib fs) (cover : TipCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456))
    (room : ∃ k, H.room m (k + unmarked K V)) (known : KnownBlocks K.tree K.known)
    (state : Selecting p H fs K V r m V' c heap) (mem : e ∈ K.known) (last : z ∈ K.known)
    (path : PathDown K.tree (OnPath K V' z) z e) (off : ¬K.tree.Joined V'.active z)
    (flag : V'.status z &&& 96#64 ≠ 0#64) (value : readLE heap (r 4 - 104#64) 8 = e)
    (moved : u 6 = 0#64 ∧ z = e ∨ u 6 = 1#64 ∧ u 5 = z) (u4 : u 4 = r 4 - 168#64)
    (u3 : u 3 = z) (u15 : u 15 = e) (u14 : u 14 = K.state) (failed : (u 13).setWidth 32 ≠ 0#32)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64FindMostWorkBase + 240#64, u, g, heap, fs⟩
      (Reached (coreAMD64FindMostWorkBase + 551#64) fs (FailedTip p H fs K V r m V' e)) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have bad : ¬Usable K.tree V.active V.status z := by
    rw [← state.narrowed.usable]
    exact fun good => flag (good.sound (known.nonzero z last) off).1.1
  have marks := condemned state.narrowed known path bad
  have worse : ¬Usable K.tree V.active V.status e := by
    rcases marks.split with rfl | ⟨one, _⟩
    · exact bad
    · exact one.2.2.2
  -- The mark loop and the last removal.
  have finish (v : Nat → Word) (g : Flags) (e1 : Memory) (V1 : ChainView) (c1 : Nat)
      (state1 : Selecting p H fs K V r m V1 c1 e1) (same : V1.tips = V'.tips)
      (status : V1.status = V'.status) (one : readLE e1 (r 4 - 96#64) 8 = e)
      (two : readLE e1 (r 4 - 104#64) 8 = z) (v4 : v 4 = r 4 - 168#64) (v3 : v 3 = z)
      (v12 : v 12 = r 4 - 96#64) (v15 : v 15 = e) (v14 : v 14 = K.state)
      (failed : (v 13).setWidth 32 ≠ 0#32) (df : Forward v) :
      Leads p lib ⟨if e = z then coreAMD64FindMostWorkBase + 536#64
          else coreAMD64FindMostWorkBase + 396#64, v, g, e1, fs⟩
        (Reached (coreAMD64FindMostWorkBase + 551#64) fs (FailedTip p H fs K V r m V' e)) := by
    refine from_there (leads_markPath host cover stack room known last (marks.imp fun x => by
      rw [Condemned, Condemned, status]
      exact id) state1 one v4 v3 v12 v15 v14 failed df) ?_
    rintro w g2 e2 ⟨W, c2, state2, sub, gone, w4, w14, df2, slot2⟩
    have ⟨code, _, _, _, _, _, _, _, _, _, set2⟩ := state2.saved
    have value2 : readLE e2 (r 4 - 104#64) 8 = z := slot2.trans two
    clear slot2
    have code' := code.chain .findMostWork
    x_run code'
    refine leads_pause (known := fun e3 => Changes [(r 4 - 176#64, 8)] e2 e3 ∧
      readLE e3 (r 4 - 176#64) 8 = 4143639#64 ∧ readLE e3 (r 4 - 104#64) 8 = z)
      ⟨by region, by x_fact, by x_fact⟩ ?_
    clear code code' value2
    rintro e3 ⟨push, ret, value3⟩
    have state3 := state2.quiet host push (changes_frozen (p := user p) push
      (by simpa using by region)) (by region) (by region) (by region)
    clear push set2
    refine (leads_dropTip (H := H) (a := r 4 - 104#64) host cover stack state3 last bad ret
      (show (4143639#64 : Word).toNat < 2 ^ 47 by decide) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by region) (by region) value3).mono ?_
    rintro ⟨_, y, _, fin, _⟩ ⟨rfl, rfl, T, none, dropped, state4, y4, kept4, df4, _⟩
    dsimp only at state4 y4 kept4 df4
    refine ⟨rfl, rfl, _, c2, state4, dropped.sub.trans (same ▸ sub), fun x inside => ?_, y4,
      (kept4 14 (by decide)).trans (by x_fact), df4⟩
    have ⟨inside, other⟩ := (dropped.mem x).mp inside
    by_cases top : e = z
    · rw [← state2.narrowed.key, top]
      exact other
    · exact gone top x inside
  -- The program starts the mark loop at the candidate.
  have front (v : Nat → Word) (g : Flags) (e1 : Memory) (V1 : ChainView)
      (state1 : Selecting p H fs K V r m V1 c e1) (same : V1.tips = V'.tips)
      (status : V1.status = V'.status) (two : readLE e1 (r 4 - 104#64) 8 = z)
      (v4 : v 4 = r 4 - 168#64) (v3 : v 3 = z) (v15 : v 15 = e) (v14 : v 14 = K.state)
      (failed : (v 13).setWidth 32 ≠ 0#32) (df : Forward v) :
      Leads p lib ⟨coreAMD64FindMostWorkBase + 293#64, v, g, e1, fs⟩
        (Reached (coreAMD64FindMostWorkBase + 551#64) fs (FailedTip p H fs K V r m V' e)) := by
    have ⟨code, _⟩ := state1.saved
    have code' := code.chain .findMostWork
    x_run code' 396 536
    refine leads_pause (known := fun e2 => Changes [(r 4 - 136#64, 48)] e1 e2 ∧
      readLE e2 (r 4 - 96#64) 8 = e ∧ readLE e2 (r 4 - 104#64) 8 = z ∧ ChainCode p e2)
      ⟨by region, by x_fact, by x_fact, code⟩ ?_
    clear code code'
    rintro e2 ⟨stores, one, two, code⟩
    have state2 := state1.quiet host stores (changes_frozen (p := user p) stores
      (by simpa using by region)) (by region) (by region) (by region)
    have code' := code.chain .findMostWork
    have next (v : Nat → Word) (g : Flags) := finish v g e2 V1 c state2 same status one two
    by_cases top : e = z
    · rw [ite_eq_left top]
      rw [ite_eq_left top] at next
      x_run code' 536
      exact next _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact)
    · rw [ite_eq_right top]
      rw [ite_eq_right top] at next
      exact next _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact)
  -- The program stores the best failed entry.
  have store (v : Nat → Word) (g : Flags) (e1 : Memory)
      (state1 : Selecting p H fs K V r m V' c e1) (two : readLE e1 (r 4 - 104#64) 8 = z)
      (v4 : v 4 = r 4 - 168#64) (v3 : v 3 = z) (v2 : v 2 = K.chainman) (v15 : v 15 = e)
      (v14 : v 14 = K.state) (failed : (v 13).setWidth 32 ≠ 0#32) (df : Forward v) :
      Leads p lib ⟨coreAMD64FindMostWorkBase + 289#64, v, g, e1, fs⟩
        (Reached (coreAMD64FindMostWorkBase + 551#64) fs (FailedTip p H fs K V r m V' e)) := by
    have ⟨code, _⟩ := state1.saved
    have slot : Owned (reads p) (writes p) 8 (K.chainman + 24#64, 8) := state1.here.slot
    have clear := state1.here.below.2.2.1
    have code' := code.chain .findMostWork
    x_run code' 293
    refine leads_pause (known := fun e2 => Changes [(K.chainman + 24#64, 8)] e1 e2 ∧
      readLE e2 (K.chainman + 24#64) 8 = e) ⟨by region, by x_fact⟩ ?_
    clear code code'
    rintro e2 ⟨stores, value2⟩
    have same := changes_frozen (p := user p) stores (by simpa using by region)
    have state2 := state1.blamed stores same value2 mem worse
    have saved2 := state1.saved.copied host same (changes_copy stores
      (List.forall_mem_singleton.mpr (clear.mono (by region)).symm)) (changes_copy stores
        (List.forall_mem_singleton.mpr (clear.mono (by region)).symm))
    exact front _ _ _ _ { state2 with saved := saved2 } rfl rfl (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_fact) (by x_fact)
  -- The program compares the work.
  have look (v : Nat → Word) (g : Flags) (e1 : Memory)
      (state1 : Selecting p H fs K V r m V' c e1) (two : readLE e1 (r 4 - 104#64) 8 = z)
      (v4 : v 4 = r 4 - 168#64) (v3 : v 3 = z) (v15 : v 15 = e) (v14 : v 14 = K.state)
      (failed : (v 13).setWidth 32 ≠ 0#32) (df : Forward v) :
      Leads p lib ⟨coreAMD64FindMostWorkBase + 250#64, v, g, e1, fs⟩
        (Reached (coreAMD64FindMostWorkBase + 551#64) fs (FailedTip p H fs K V r m V' e)) := by
    have ⟨code, _⟩ := state1.saved
    have fields : Shown (reads p) 8 (K.state + 72#64, 32) := state1.here.fields
    have chainman := state1.here.chainman
    have slot : Owned (reads p) (writes p) 8 (K.chainman + 24#64, 8) := state1.here.slot
    have worst := state1.here.worst
    have code' := code.chain .findMostWork
    x_run code' 255 293
    rw [ite_eq_right failed]
    x_run code' 268 289
    refine leads_branch (fun none => ?_) fun some => ?_
    · exact store _ _ _ state1 two (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact)
    obtain ⟨second, away⟩ := state1.here.worstAt some
    have shown : Shown (reads p) 8 (e, 152) := (state1.here.entries e mem).shown
    have clear := state1.here.below.2.2.2.2.2 e mem
    x_run code'
    refine leads_pause (known := fun e2 => Changes [(r 4 - 176#64, 8)] e1 e2 ∧
      readLE e2 (r 4 - 176#64) 8 = 4143369#64 ∧ readLE e2 (r 4 - 104#64) 8 = z)
      ⟨by region, by x_fact, by x_fact⟩ ?_
    clear code code' chainman worst two
    rintro e2 ⟨push, ret, two⟩
    have state2 := state1.quiet host push (changes_frozen (p := user p) push
      (by simpa using by region)) (by region) (by region) (by region)
    clear push
    have ⟨code, _⟩ := state2.saved
    have low : Part (r 4 + 18446744073709551440#64 - 24#64, 24) (selectStack r) := by region
    have away := away.mono low
    have second : Shown (reads p) 4 (V'.worst + 40#64, 32) := second
    x_call (leads_uintCompare) host code.uint with q e3 changes result
    have state3 := state2.quiet host changes (changes_frozen (p := user p) changes
      (by simpa using by region)) (by region) (by region) (by region)
    replace two : readLE e3 (r 4 - 104#64) 8 = z := by x_fact
    have chainman := state3.here.chainman
    clear changes
    have code' := code.chain .findMostWork
    x_run code' 285 293
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · exact front _ _ _ _ state3 rfl rfl two (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact)
    · x_run code' 289
      exact store _ _ _ state3 two (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact)
  have ⟨code, _⟩ := state.saved
  have code' := code.chain .findMostWork
  x_run code' 245 250
  rcases moved with ⟨u6, rfl⟩ | ⟨u6, u5⟩
  · rw [u6, ite_eq_left (by decide)]
    exact look _ _ _ state value u4 u3 u15 u14 failed df
  · rw [u6, ite_eq_right (by decide)]
    x_run code' 250
    refine leads_pause (known := fun e2 => Changes [(r 4 - 104#64, 8)] heap e2 ∧
      readLE e2 (r 4 - 104#64) 8 = z) ⟨by region, by x_fact⟩ ?_
    clear code code'
    rintro e2 ⟨stores, two⟩
    exact look _ _ _ (state.quiet host stores (changes_frozen (p := user p) stores
      (by simpa using by region)) (by region) (by region) (by region)) two u4 u3 u15 u14 failed df

end BtcLean.Impl.ISA.X86.Chain
