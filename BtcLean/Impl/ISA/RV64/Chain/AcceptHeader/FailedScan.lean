import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Distinct
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor.Overload
import BtcLean.Impl.ISA.RV64.Chain.TreeNext

/-!
  # The search for a failed ancestor in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `scan_failed`: the function finds an entry of the set of failed entries on the branch of the
    previous header, or there is none.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What the search returns. The pointer to a failed entry on the branch is in register 27. -/
def Scanned (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell c : Word)
    (I : HeaderIndex) (x : BlockHeader) (y : Word) (R : List (Word × Nat)) (d : Nat)
    (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  ((∀ n ∈ I.failed.list, ∀ e ∈ I.branch y, e.1 ≠ I.failedKey n) ∧
    Reached (coreRV64AcceptBlockHeaderBase + 208#64) (fun v out => Regs cell c r v ∧
      Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out) s) ∨
  ∃ n ∈ I.failed.list, ∃ e ∈ I.branch y, e.1 = I.failedKey n ∧
    Reached (coreRV64AcceptBlockHeaderBase + 1094#64) (fun v out => Regs cell c r v ∧
      v 20 = y + 40#64 ∧ v 25 = r 11 + 4#64 ∧ v 27 = I.failedKey n ∧
        Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out) s

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c n y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {xs ys : List Word}

set_option maxRecDepth 65536 in
/-- The function looks at the failed entry in the node `n` of the set and at those behind it. -/
theorem scan_failed (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (mem : y ∈ I.nodes)
    (split : I.failed.list = xs ++ n :: ys)
    (before : ∀ s ∈ xs, ∀ e ∈ I.branch y, e.1 ≠ I.failedKey s) (fresh : FreshState p H (r 12) heap)
    (regs : Regs cell c r u) (u19 : u 19 = n) (u20 : u 20 = y + 40#64)
    (u25 : u 25 = r 11 + 4#64) (u26 : u 26 = c + 3272#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1064#64, u, heap⟩
      (Scanned p lib H cell c I x y R d r m) := by
  generalize size : ys.length = k
  induction k using Nat.strong_induction_on generalizing xs ys n u heap with | h k ih
  subst size
  have index := now.index site gap
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have inside : n ∈ I.failed.list := by simp [split]
  have own := index.failed.own n inside
  have key := index.failed.holds n inside
  obtain ⟨z, node, name, flag⟩ := index.marked n inside
  have entry := (index.entries z node).1
  have object := (index.table.nodes z node).shown
  have height : readLE heap (z + 64#64) 4 = BitVec.ofNat 64 (I.below z).length := by
    have := entry.height
    rwa [BitVec.add_assoc] at this
  have low := index.low z node
  have status := index.status z node
  rw [name] at key
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  have small' := entry.small
  rw [narrow_ofNat, signed_small small']
  have chain := index.entries y mem
  have low' : r 2 - 544#64 - 32#64 = r 2 - 576#64 := by
    rw [BitVec.sub_sub]
    rfl
  have part : Part (r 2 - 576#64, 32) (deep r) := by region
  have quiet (out : Memory) (changes : Changes [(r 2 - 576#64, 32)] heap out) :
      Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out := by
    have step : Since H [] [deep r] 0 heap out :=
      (Since.changes changes (List.forall_mem_singleton.mpr (taken_part (now.under site)
        (show Part (r 2 - 576#64, 32) (r 2 - 17792#64, 17248) by region)))).parts
          (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
    have after := now.quiet site all step (changes_frozen changes (by simpa using by region))
    exact ⟨after, after.fresh site fresh (step.copy fresh.taken (List.forall_mem_singleton.mpr
      (site.stateGap.mono (by region))))⟩
  have next (v : Nat → Word) (out : Memory) (now : Inside p lib H cell x R d [] r m out)
      (fresh : FreshState p H (r 12) out)
      (away : ∀ e ∈ I.branch y, e.1 ≠ I.failedKey n) (regs : Regs cell c r v) (v19 : v 19 = n)
      (v20 : v 20 = y + 40#64) (v25 : v 25 = r 11 + 4#64) (v26 : v 26 = c + 3272#64) :
      Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1048#64, v, out⟩
        (Scanned p lib H cell c I x y R d r m) := by
    have set := (now.index site gap).failed
    have ⟨v2, v8, v9, v18, v21, v22, v23, v24, kept⟩ := regs
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, hold, bytes, null⟩ := now.frame.host
    have object := set.object
    have live : c + 3272#64 ≠ 0#64 := by
      intro zero
      rw [zero] at object
      exact null (object.read.2 0 (by decide))
    have code' := now.frame.code.index .acceptBlockHeader
    rv_run code'
    rv_call (leads_treeNext now.frame.code.index set.tree set.nodup set.shown live split)
      with q fin changes found
    have step : Since H [] [deep r] 0 out fin := (Since.changes changes (by simp)).parts (by simp)
    have now := now.quiet site all step (changes_frozen changes (by simp))
    have fresh := now.fresh site fresh (step.copy fresh.taken (List.forall_mem_singleton.mpr
      (site.stateGap.mono (by region))))
    have code' := now.frame.code.index .acceptBlockHeader
    have all' (s : Word) (mem : s ∈ xs ++ [n]) : ∀ e ∈ I.branch y, e.1 ≠ I.failedKey s :=
      (List.mem_append.mp mem).elim (before s) fun mem => List.mem_singleton.mp mem ▸ away
    rv_run code' 208 1064
    cases ys with
    | nil =>
      rw [List.headD_nil, ite_eq_left rfl]
      refine .done (.inl ⟨by rwa [split], rfl, ?_, now, fresh⟩)
      exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by dsimp only; rv_keeps⟩
    | cons n' ys =>
      have found : q 10 = n' := found
      have other : c + 3272#64 ≠ n' := by
        have := set.nodup
        rw [split] at this
        exact fun same => (List.nodup_cons.mp this).1 (by simp [same])
      rw [List.headD_cons, ite_eq_right other]
      refine ih ys.length (by rw [List.length_cons]; omega) now (xs := xs ++ [n]) (n := n')
        (by simp [split])
        all' fresh ?_ ?_ ?_ ?_ ?_ rfl
      · exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_keeps⟩
      all_goals rv_fact
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, hold, bytes, null⟩ := now.frame.host
  rv_call (leads_ancestorOf (es := I.branch y) (h := (I.below z).length) (cell := cell)
    now.frame.host now.frame.code.checks.header now.frame.code.index (chain := chain)
      (some := by simp [HeaderIndex.branch]) (tip := by simp only [↓readPut]; rfl))
    with q out changes found
  rw [low'] at changes
  obtain ⟨now, fresh⟩ := quiet out changes
  have regs : Regs cell c r q := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have height : readLE out (z + 40#64 + 24#64) 4 = BitVec.ofNat 64 (I.below z).length :=
    entry.height
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 1048
  refine leads_branch (fun same => ?_) fun other => ?_
  · have lt : (I.below z).length < (I.branch y).length := by
      by_contra high
      rw [ite_eq_right high] at same
      have own := (index.table.nodes z node).shown
      exact now.frame.host.live (a := z + 40#64) (by region) same
    rw [ite_eq_left lt] at same
    obtain ⟨e, tail, eq⟩ := List.exists_cons_of_length_pos
      (l := (I.branch y).below (I.below z).length) (by rw [length_below lt]; omega)
    have on : e ∈ I.branch y := List.mem_of_mem_drop (by
      change e ∈ (I.branch y).below (I.below z).length
      simp [eq])
    rw [eq] at same
    have named : e.1 = I.failedKey n := by
      rw [name]
      exact same.symm
    have index := now.index site gap
    have status := index.status z node
    have flag : readLE out (z + 128#64) 4 &&& 32#64 ≠ 0#64 := by
      obtain ⟨z', _, name', flag⟩ := index.marked n inside
      rwa [show z = z' from (add_left_inj _).mp (name.symm.trans name')]
    have flags := status_flags (readLE out (z + 128#64) 4) (f := 32) (by decide)
    rv_run code' 1094
    rw [ite_eq_right (fun zero => flag (flags.symm.trans zero))]
    exact .done (.inr ⟨n, inside, e, on, named, rfl, ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩,
      by rv_fact, by rv_fact, by rv_fact; exact name.symm, now, fresh⟩)
  · refine next q out now fresh (fun e mem same => other ?_) regs (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact)
    rw [name] at same
    obtain ⟨lt, tip⟩ := chain.found mem (by rwa [same]) (by omega)
    rw [ite_eq_left lt, tip, same]

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
