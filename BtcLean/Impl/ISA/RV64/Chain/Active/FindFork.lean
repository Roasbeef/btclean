import BtcLean.Impl.ISA.BlockImages.CoreChainRV64
import BtcLean.Impl.ISA.RV64.Chain.Active.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Above
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
  # The search for the last common block in Core on RV64

  Checked claims:
  * `leads_findFork`: `CChain::FindFork` returns the last entry of a branch that is in the active
    chain, or null if there is none.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The entry `x` is the last entry of the branch `es` in the active chain. It is zero if the two
chains have no entry in common. -/
def ForkOf (es : Branch) (active : List Word) (x : Word) : Prop :=
  x = 0#64 ∧ (∀ k < es.length, active[k]? ≠ some (es.below k).tip) ∨
    ∃ k < es.length, x = (es.below k).tip ∧ active[k]? = some x ∧
      ∀ j, k < j → j < es.length → active[j]? ≠ some (es.below j).tip

variable {p : Permissions} {lib : Library} {cell a c : Word} {active : List Word} {es : Branch}
  {k n : Nat} {m heap : Memory} {r u : Nat → Word}

/-- The saved registers. -/
private def ForkSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ Linked p CoreChainRV64.image heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = readLE heap cell 8

/-- The registers of the loop. -/
private def ForkRegs (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 48#64 ∧ u 18 = cell ∧ Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r

/-- What the function returns. -/
private abbrev ForkDone (r : Nat → Word) (m : Memory) (es : Branch) (active : List Word) :
    State → Prop :=
  Returned ⟨coreRV64FindForkBase, r, m⟩ [(r 2 - 80#64, 80)] fun q _ => ForkOf es active (q 10)

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem fork_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 80#64, 80)) (saved : ForkSaved p lib cell r heap)
    (regs : ForkRegs cell r u) (changes : Changes [(r 2 - 80#64, 80)] m heap)
    (fork : ForkOf es active (u 10)) :
    Leads p lib ⟨coreRV64FindForkBase + 86#64, u, heap⟩ (ForkDone r m es active) := by
  obtain ⟨host, code, s1, s8, s9, s18, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u2, u18, kept⟩ := regs
  have code' := code .findFork
  rv_run code'
  rv_run code'
  exact leads_back link rfl (by rv_fact) (by rv_keeps) changes fork

set_option maxRecDepth 65536 in
/-- The loop at the entry with the height `k` of the branch. -/
private theorem fork_loop (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 80#64, 80)) (saved : ForkSaved p lib cell r heap)
    (chain : ChainAt p c a active heap) (branch : BranchAt p es heap) (small : es.length ≤ 2 ^ 31)
    (changes : Changes [(r 2 - 80#64, 80)] m heap) (lt : k < es.length)
    (above : ∀ j, k < j → j < es.length → active[j]? ≠ some (es.below j).tip)
    (regs : ForkRegs cell r u) (u8 : u 8 = BitVec.ofNat 64 active.length) (u9 : u 9 = a)
    (tip : u 11 = (es.below k).tip) (u15 : u 15 = BitVec.ofNat 64 k) :
    Leads p lib ⟨coreRV64FindForkBase + 44#64, u, heap⟩ (ForkDone r m es active) := by
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  obtain ⟨host, code, _⟩ := id saved
  have ⟨u2, u18, kept⟩ := id regs
  have ⟨_, _, _, short, array, items⟩ := id chain
  have code' := code .findFork
  have size := length_below lt
  have here := branch.below k
  obtain ⟨e, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  have length : rest.length = k := by simpa [cut] using size
  rw [cut] at here
  have entry := here.1
  have links := entry.links.shown
  have previous := entry.previous
  have u11 : u 11 = e.1 := by rw [tip, cut]; rfl
  clear tip
  -- The program goes on to the previous entry.
  have next (v : Nat → Word) (v2 : v 2 = u 2) (v8 : v 8 = u 8) (v9 : v 9 = u 9) (v11 : v 11 = u 11)
      (kept' : Keeps [3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u)
      (off : active[k]? ≠ some (es.below k).tip) :
      Leads p lib ⟨coreRV64FindForkBase + 62#64, v, heap⟩ (ForkDone r m es active) := by
    rv_run code' 84 44
    cases k with
    | zero =>
      obtain rfl := List.eq_nil_of_length_eq_zero length
      rw [Branch.tip, ite_eq_left rfl]
      rv_run code' 86
      refine fork_exit link stack saved ⟨by rv_fact, by rv_fact, by rv_keeps⟩ changes
        (.inl ⟨by rv_fact, fun j lt => ?_⟩)
      cases j with
      | zero => exact off
      | succ j => exact above _ (Nat.succ_pos j) lt
    | succ k =>
      have lower : es.below k = rest := by
        rw [← below_below (Nat.le_succ k) lt, cut, below_cons (by omega)]
        have top := below_top (es := rest)
        rwa [length, Nat.add_sub_cancel] at top
      have above' := branch.below k
      rw [lower] at above'
      obtain ⟨f, low, rfl⟩ := List.exists_cons_of_length_eq_add_one length
      have links' := above'.1.links.shown
      have height := above'.1.height
      have size' : low.length = k := by simpa using length
      rw [size'] at height
      rw [ite_eq_right (above'.live host (List.cons_ne_nil _ _))]
      rw [Branch.tip]
      have form := height_form (n := k) (by omega)
      rv_run code' 44
      rw [form.1]
      refine ih k (Nat.lt_succ_self k) (by omega) (fun j up lt => ?_) ⟨by rv_fact, by rv_fact,
        by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rw [lower, Branch.tip]; rv_fact) (by rv_fact)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt up) with more | rfl
      · exact above j more lt
      · exact off
  have form := height_form (n := k) (by omega)
  have form' := height_form short
  rv_run code' 62
  rw [ite_eq_right (by rw [form.2]; omega)]
  rv_run code' 62
  rw [form.2, form'.2]
  refine leads_branch (fun high => ?_) fun low => ?_
  · refine next _ rfl rfl rfl rfl (by rv_keeps) ?_
    rw [List.getElem?_eq_none (by omega)]
    simp
  have low : k < active.length := by omega
  obtain ⟨cell, value⟩ := chain.place low
  rw [BitVec.add_comm a] at cell value
  rv_run code' 86 62
  refine leads_branch (fun same => ?_) fun other => ?_
  · refine fork_exit link stack saved ⟨by rv_fact, by rv_fact, by rv_keeps⟩ changes
      (.inr ⟨k, lt, ?_, ?_, above⟩)
    · rw [cut]
      exact (by rv_fact : _ = active[k]).trans same.symm
    · exact (List.getElem?_eq_getElem low).trans (congrArg some (by rv_fact))
  · refine next _ rfl rfl rfl rfl (by rv_keeps) ?_
    rw [List.getElem?_eq_getElem low, cut]
    exact fun same => other (Option.some.inj same).symm

set_option maxRecDepth 65536 in
/-- `FindFork` returns the last entry of the branch with the tip A1 that is in the active chain at
A0. -/
theorem leads_findFork (host : Host p lib cell m) (code : Linked p CoreChainRV64.image m)
    (codes : Linked p CoreHeaderRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 80#64, 80))
    (chain : ChainAt p (r 10) a active m)
    (vector : Apart (r 2 - 80#64, 80) (r 10, 16))
    (items : Apart (r 2 - 80#64, 80) (a, 8 * active.length)) (some : active ≠ [])
    (branch : BranchAt p es m) (tip : r 11 = es.tip) :
    Leads p lib ⟨coreRV64FindForkBase, r, m⟩
      (Returned ⟨coreRV64FindForkBase, r, m⟩ [(r 2 - 80#64, 80)] fun q _ =>
        ForkOf es active (q 10)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨shown, first, last, short, array, _⟩ := id chain
  have code' := code .findFork
  rv_run code' 26
  refine leads_pause (known := fun e => Changes [(r 2 - 48#64, 48)] m e ∧ ForkSaved p lib cell r e ∧
    Linked p CoreHeaderRV64.image e ∧ BranchAt p es e) ⟨by region, ⟨by assumption, by assumption,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, saved, codes, branch⟩
  have part : Part (r 2 - 48#64, 48) (r 2 - 80#64, 80) := by region
  have changes : Changes [(r 2 - 80#64, 80)] m mid :=
    stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  have chain := chain.copied
    (changes_copy changes (List.forall_mem_singleton.mpr vector))
    (changes_copy changes (List.forall_mem_singleton.mpr items))
  have ⟨host, code, _⟩ := id saved
  have code' := code .findFork
  cases es with
  | nil =>
    rw [Branch.tip] at tip
    rv_run code' 86
    rv_run code' 86
    exact fork_exit link stack saved ⟨by rv_fact, by rv_fact, by rv_keeps⟩ changes
      (.inl ⟨by rv_fact, fun j lt => absurd lt (by simp)⟩)
  | cons e rest =>
    rw [Branch.tip] at tip
    have entry := branch.1
    have links := entry.links.shown
    have height := entry.height
    have low := entry.small
    have live := branch.live host (List.cons_ne_nil _ _)
    rw [Branch.tip] at live
    have ⟨_, first, last, _, _, _⟩ := id chain
    have form := height_form low
    have form' := height_form short
    rv_run code' 28
    rw [ite_eq_right live]
    rv_run code' 44 70
    rw [vector_size short, form.1, form.2, form'.2]
    refine leads_branch (fun high => ?_) fun more => ?_
    · have size : 0 < active.length := List.length_pos_iff.mpr some
      have target : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 active.length +
          18446744073709551615#64)) = BitVec.ofNat 64 (active.length - 1) := by
        have one := (height_form (n := active.length - 1) (by omega)).1
        rw [← one, show active.length = active.length - 1 + 1 by omega, BitVec.ofNat_add,
          BitVec.add_assoc, Nat.add_sub_cancel,
          show 1#64 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]
      rv_run code'
      rw [target]
      have mine : r 2 - 48#64 - 32#64 = r 2 - 80#64 := by rw [BitVec.sub_sub]; rfl
      rv_call (leads_getAncestor (es := e :: rest) (h := active.length - 1) (cell := cell)
        (tip := by rw [Branch.tip]; rv_fact) (lt := by rw [List.length_cons]; omega)) with
        q out changes2 found
      have low : Part (r 2 + 18446744073709551568#64 - 32#64, 32) (r 2 - 80#64, 80) := by region
      have stage : ForkSaved p lib cell r out := by
        obtain ⟨_, _, s1, s8, s9, s18, sg⟩ := saved
        have guard : readLE out cell 8 = readLE mid cell 8 := by rv_fact
        exact ⟨host, code, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
      have chain := chain.copied
        (changes_copy changes2 (List.forall_mem_singleton.mpr (vector.mono low)))
        (changes_copy changes2 (List.forall_mem_singleton.mpr (items.mono low)))
      have lt : active.length - 1 < (e :: rest).length := by rw [List.length_cons]; omega
      have size := length_below lt
      have here := branch.below (active.length - 1)
      obtain ⟨f, more, cut⟩ := List.exists_cons_of_length_eq_add_one size
      rw [cut] at here found size
      rw [Branch.tip] at found
      have links := here.1.links.shown
      have height := here.1.height
      rw [show more.length = active.length - 1 by simpa using size] at height
      have form := height_form (n := active.length - 1) (by omega)
      have live := here.live host (List.cons_ne_nil _ _)
      rw [Branch.tip] at live
      have code' := code .findFork
      rv_run code' 66 84
      rw [ite_eq_right live]
      rv_run code' 44
      rw [form.1]
      refine fork_loop link stack stage chain branch (by simpa using Nat.succ_le_of_lt entry.small)
        (changes.trans (changes2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩))) lt
        (fun j up _ => ?_) ⟨by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
        (by rw [cut, Branch.tip]; rv_fact) (by rv_fact)
      rw [List.getElem?_eq_none (by omega)]
      simp
    · refine fork_loop link stack saved chain branch (by simpa using Nat.succ_le_of_lt low)
        changes (k := rest.length) (by simp) (fun j up lt => ?_)
        ⟨by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) ?_ (by rv_fact)
      · simp only [List.length_cons] at lt
        omega
      · have top := below_top (es := e :: rest)
        rw [List.length_cons, Nat.add_sub_cancel] at top
        rw [top, Branch.tip]
        rv_fact

end BtcLean.Impl.ISA.RV64.Chain
