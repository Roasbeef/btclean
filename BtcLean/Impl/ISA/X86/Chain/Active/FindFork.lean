import BtcLean.Impl.ISA.BlockImages.CoreChainAMD64
import BtcLean.Impl.ISA.RV64.Chain.Active.FindFork
import BtcLean.Impl.ISA.X86.Chain.GetAncestor
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The search for the last common block in Core on x86-64

  Checked claims:
  * `vector_count`: the number of entries in the active chain.
  * `leads_findFork`: `CChain::FindFork` returns the last entry of a branch that is in the active
    chain, or null if there is none.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt ChainAt ForkOf below_below below_cons below_top
  changes_copy height_form length_below vector_size)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {a c fs : Word} {active : List Word} {es : Branch}
  {k n : Nat} {m heap : Memory} {r u : Nat → Word} {f g : Flags}

/-- The number of entries that the program computes from the two pointers of a vector. -/
theorem vector_count (small : n < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.sshiftRight (a + BitVec.ofNat 64 (8 * n) - a) 3) =
      BitVec.ofNat 32 n := by
  have wide := vector_size (a := a) small
  rw [← narrow_ofNat, ← wide]
  generalize BitVec.setWidth 32 (BitVec.sshiftRight (a + BitVec.ofNat 64 (8 * n) - a) 3) = w
  bv_decide

/-- The code and the saved registers. -/
private def ForkSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  Linked p CoreChainAMD64.image heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 5 ∧ readLE heap (r 4 - 16#64) 8 = r 3 ∧
    readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8

/-- The registers of the loop. -/
private def ForkRegs (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 40#64 ∧ Keeps [12, 13, 14, 15] u r ∧ Forward u

/-- What the function returns. -/
private abbrev ForkDone (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (es : Branch)
    (active : List Word) : State → Prop :=
  Returned saved ⟨coreAMD64FindForkBase, r, f, m, fs⟩ [(r 4 - 72#64, 72)] fun q _ =>
    ForkOf es active (q 0)

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem fork_exit (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 72#64, 72)) (top : Shown (reads p) 8 (r 4, 8))
    (saved : ForkSaved p fs r m heap) (regs : ForkRegs r u)
    (changes : Changes [(r 4 - 72#64, 72)] m heap) (fork : ForkOf es active (u 0)) :
    Leads p lib ⟨coreAMD64FindForkBase + 92#64, u, g, heap, fs⟩ (ForkDone r f m fs es active) := by
  obtain ⟨code, back, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u4, kept, df⟩ := regs
  have code' := code .findFork
  x_run code'
  x_run code'
  x_return
  exact fork

set_option maxRecDepth 65536 in
/-- The loop at the entry with the height `k` of the branch. -/
private theorem fork_loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 72#64, 72)) (top : Shown (reads p) 8 (r 4, 8))
    (saved : ForkSaved p fs r m heap)
    (chain : ChainAt (user p) c a active heap) (branch : BranchAt (user p) es heap)
    (small : es.length ≤ 2 ^ 31)
    (changes : Changes [(r 4 - 72#64, 72)] m heap) (lt : k < es.length)
    (above : ∀ j, k < j → j < es.length → active[j]? ≠ some (es.below j).tip)
    (regs : ForkRegs r u) (u3 : u 3 = BitVec.ofNat 64 active.length) (u5 : u 5 = a)
    (tip : u 0 = (es.below k).tip) (u2 : u 2 = BitVec.ofNat 64 k) :
    Leads p lib ⟨coreAMD64FindForkBase + 77#64, u, g, heap, fs⟩ (ForkDone r f m fs es active) := by
  induction k using Nat.strong_induction_on generalizing u g with
  | _ k ih =>
  obtain ⟨code, _⟩ := id saved
  have ⟨u4, kept, df⟩ := id regs
  have ⟨_, _, _, short, array, items⟩ := id chain
  have code' := code .findFork
  have size := length_below lt
  have here := branch.below k
  obtain ⟨e, rest, cut⟩ := List.exists_cons_of_length_eq_add_one size
  have length : rest.length = k := by simpa [cut] using size
  rw [cut] at here
  have entry := here.1
  have links : Shown (reads p) 8 _ := entry.links.shown
  have previous := entry.previous
  have u0 : u 0 = e.1 := by rw [tip, cut]; rfl
  clear tip
  -- The program goes on to the previous entry.
  have next (v : Nat → Word) (g : Flags) (v2 : v 4 = u 4) (v8 : v 3 = u 3) (v9 : v 5 = u 5)
      (v11 : v 0 = u 0) (kept' : Keeps [12, 13, 14, 15] v u) (dv : Forward v)
      (off : active[k]? ≠ some (es.below k).tip) :
      Leads p lib ⟨coreAMD64FindForkBase + 64#64, v, g, heap, fs⟩
        (ForkDone r f m fs es active) := by
    x_run code' 92 77
    cases k with
    | zero =>
      obtain rfl := List.eq_nil_of_length_eq_zero length
      rw [Branch.tip, ite_eq_left rfl]
      refine fork_exit host link stack top saved ⟨by x_fact, by x_keeps, by x_fact⟩ changes
        (.inl ⟨by x_fact, fun j lt => ?_⟩)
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
      have links' : Shown (reads p) 8 _ := above'.1.links.shown
      have height := above'.1.height
      have size' : low.length = k := by simpa using length
      rw [size'] at height
      have live := host.live (a := f.1) (by region)
      rw [Branch.tip, ite_eq_right live]
      have form := height_form (n := k) (by omega)
      x_run code' 77
      rw [form.1]
      refine ih k (Nat.lt_succ_self k) (by omega) (fun j up lt => ?_) ⟨by x_fact, by x_keeps,
        by x_fact⟩ (by x_fact) (by x_fact) (by rw [lower, Branch.tip]; x_fact) (by x_fact)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt up) with more | rfl
      · exact above j more lt
      · exact off
  have narrow (i : Nat) (small : i < 2 ^ 31) :
      (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toInt = i := by
    rw [narrow_ofNat, toInt_small32 small]
  x_run code' 64
  rw [narrow _ short, narrow _ (by omega)]
  refine leads_branch (fun high => ?_) fun low => ?_
  · refine next _ _ rfl rfl rfl rfl (by x_keeps) (by x_fact) ?_
    rw [List.getElem?_eq_none (by omega)]
    simp
  have low : k < active.length := by omega
  obtain ⟨cell, value⟩ := chain.place low
  have cell : Shown (reads p) 8 _ := cell
  x_run code' 64 92
  rw [narrow _ (by omega), ite_eq_right (by omega)]
  x_run code' 64 92
  refine leads_branch (fun same => ?_) fun other => ?_
  · refine fork_exit host link stack top saved ⟨by x_fact, by x_keeps, by x_fact⟩ changes
      (.inr ⟨k, lt, ?_, ?_, above⟩)
    · rw [cut]
      exact u0
    · exact (List.getElem?_eq_getElem low).trans (congrArg some (same.trans u0.symm))
  · refine next _ _ rfl rfl rfl rfl (by x_keeps) (by x_fact) ?_
    rw [List.getElem?_eq_getElem low, cut]
    exact fun same => other (Option.some.inj same)

set_option maxRecDepth 65536 in
/-- `FindFork` returns the last entry of the branch with the tip RSI that is in the active chain at
RDI. -/
theorem leads_findFork (host : Host p lib fs) (code : Linked p CoreChainAMD64.image m)
    (codes : Linked p CoreHeaderAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 72#64, 72))
    (top : Shown (reads p) 8 (r 4, 8)) (chain : ChainAt (user p) (r 7) a active m)
    (vector : Apart (r 4 - 72#64, 72) (r 7, 16))
    (items : Apart (r 4 - 72#64, 72) (a, 8 * active.length)) (some : active ≠ [])
    (branch : BranchAt (user p) es m) (tip : r 6 = es.tip) :
    Leads p lib ⟨coreAMD64FindForkBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64FindForkBase, r, f, m, fs⟩ [(r 4 - 72#64, 72)] fun q _ =>
        ForkOf es active (q 0)) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .findFork
  x_run code' 26
  refine leads_pause (known := fun e => Changes [(r 4 - 40#64, 40)] m e ∧ ForkSaved p fs r m e ∧
    Linked p CoreHeaderAMD64.image e ∧ BranchAt (user p) es e) ⟨by region, ⟨by assumption,
      by x_fact, by x_fact, by x_fact, by x_fact⟩, by assumption, by assumption⟩ ?_
  clear code code' codes
  have before := branch
  clear branch
  rintro mid ⟨stores, saved, codes, branch⟩
  have part : Part (r 4 - 40#64, 40) (r 4 - 72#64, 72) := by region
  have changes : Changes [(r 4 - 72#64, 72)] m mid :=
    stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
  have ⟨shown, first, last, short, _, _⟩ := id chain
  have shown : Shown (reads p) 8 _ := shown
  have chain := chain.copied
    (changes_copy changes (List.forall_mem_singleton.mpr vector))
    (changes_copy changes (List.forall_mem_singleton.mpr items))
  have ⟨code, _⟩ := id saved
  have code' := code .findFork
  cases es with
  | nil =>
    rw [Branch.tip] at tip
    x_run code' 92
    x_run code' 92
    exact fork_exit host link stack top saved ⟨by x_fact, by x_keeps, by x_fact⟩ changes
      (.inl ⟨by x_fact, fun j lt => absurd lt (by simp)⟩)
  | cons e rest =>
    rw [Branch.tip] at tip
    have entry := branch.1
    have links : Shown (reads p) 8 _ := entry.links.shown
    have height := entry.height
    have low := entry.small
    have live := host.live (a := e.1) (by region)
    have form := height_form low
    x_run code' 77
    rw [ite_eq_right live]
    x_run code' 77 120
    rw [form.1, vector_count short, narrow_ofNat, toInt_small32 low, toInt_small32 short,
      wide_small (by omega)]
    refine leads_branch (fun more => ?_) fun high => ?_
    · refine fork_loop host link stack top saved chain branch
        (by simpa using Nat.succ_le_of_lt low) changes (k := rest.length) (by simp)
        (fun j up lt => ?_) ⟨by x_fact, by x_keeps, by x_fact⟩ (by x_fact) (by x_fact) ?_
        (by x_fact)
      · simp only [List.length_cons] at lt
        omega
      · have top := below_top (es := e :: rest)
        rw [List.length_cons, Nat.add_sub_cancel] at top
        rw [top, Branch.tip]
        x_fact
    · have size : 0 < active.length := List.length_pos_iff.mpr some
      x_run code'
      rw [vector_count short]
      have target : BitVec.ofNat 32 active.length - 1#32 = BitVec.ofNat 32 (active.length - 1) := by
        rw [show active.length = active.length - 1 + 1 by omega, BitVec.ofNat_add,
          Nat.add_sub_cancel]
        exact BitVec.add_sub_cancel _ _
      rw [target]
      refine leads_pause (known := fun h => Changes [(r 4 - 48#64, 8)] mid h ∧
        readLE h (r 4 - 48#64) 8 = 4633651#64 ∧ Linked p CoreChainAMD64.image h ∧
          Linked p CoreHeaderAMD64.image h ∧ BranchAt (user p) (e :: rest) h)
        ⟨by region, by x_fact, code, codes, branch⟩ ?_
      clear code code' codes branch entry before
      rintro mid1 ⟨push, ret, code, codes, branch⟩
      x_call (leads_getAncestor (es := e :: rest) (h := active.length - 1)
        (tip := by rw [Branch.tip]; x_fact) (lt := by rw [List.length_cons]; omega)) host codes
        with q out changes2 found
      have changes3 : Changes [(r 4 - 72#64, 72)] mid out :=
        (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
          (changes2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      have stage : ForkSaved p fs r m out := by
        obtain ⟨_, back, s5, s3, sg⟩ := saved
        exact ⟨code, by x_fact, by x_fact, by x_fact, by x_fact⟩
      have chain := chain.copied
        (changes_copy changes3 (List.forall_mem_singleton.mpr vector))
        (changes_copy changes3 (List.forall_mem_singleton.mpr items))
      have lt : active.length - 1 < (e :: rest).length := by rw [List.length_cons]; omega
      have size := length_below lt
      have here := branch.below (active.length - 1)
      obtain ⟨f, more, cut⟩ := List.exists_cons_of_length_eq_add_one size
      rw [cut] at here found size
      rw [Branch.tip] at found
      have links : Shown (reads p) 8 _ := here.1.links.shown
      have height := here.1.height
      rw [show more.length = active.length - 1 by simpa using size] at height
      have form := height_form (n := active.length - 1) (by omega)
      have live := host.live (a := f.1) (by region)
      have code' := code .findFork
      x_run code' 73 136
      rw [ite_eq_right live]
      x_run code' 77
      rw [form.1]
      refine fork_loop host link stack top stage chain branch
        (by simpa using Nat.succ_le_of_lt low) (changes.trans changes3) lt
        (fun j up _ => ?_) ⟨by x_fact, by x_keeps, by x_fact⟩ (by x_fact) (by x_fact)
        (by rw [cut, Branch.tip]; x_fact) (by x_fact)
      rw [List.getElem?_eq_none (by omega)]
      simp

end BtcLean.Impl.ISA.X86.Chain
