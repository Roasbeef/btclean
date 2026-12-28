import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveRun

/-!
  # Core's `ActivateBestChain` on RV64 chooses the best candidate

  An inner round of the loop looks for the best candidate if it has none. The round goes on only
  if there is a candidate that is not the tip of the active chain.

  Checked claims:
  * `leads_search`: the program goes on with the best candidate, or it stops since there is none or
    since it is the tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict : Word} {s t : σ} {r q : Nat → Word} {m heap : Memory}
  {goal : State → Prop}

/-- The callee saved registers that the search does not change. S6 has the candidate. -/
def searchKept : List Nat := [3, 4, 8, 9, 18, 19, 20, 21, 23, 24, 25, 26, 27]

/-- The state after the search. The tip is the same, and there is not more work left. Ranges in use
outside the node, the stack of the callee and one word of the frame are the same. -/
structure DriveSought (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : DrivePlace)
    (M : DriveModel σ) (verdict cell : Word) (r : Nat → Word) (m : Memory) (s : σ)
    (q : Nat → Word) (heap : Memory) (t : σ) (o : Nat → Word) (out : Memory) (z : σ) : Prop where
  /-- The facts of both loops. -/
  run : DriveRun p lib H P M verdict cell r m s o out z
  /-- The registers. -/
  regs : Keeps searchKept o q
  /-- The node. -/
  holds : M.holds z [] out
  /-- The tip. -/
  tip : M.tip z = M.tip t
  /-- The work that is left. -/
  rank : M.rank z ≤ M.rank t
  /-- The new ranges of the node. -/
  grows : Grows H (M.parts t) (M.parts z) heap
  /-- Other ranges keep their bytes. -/
  copy : ∀ a n, H.Owned heap a n → Outer (M.parts t) (a, n) →
    Apart (r 2 - 2098160#64, 2097152) (a, n) → Apart (r 2 - 992#64, 8) (a, n) → Copy heap out a a n
  /-- Ranges outside the node stay in use. -/
  owned : ∀ a n, H.Owned heap a n → Outer (M.parts t) (a, n) → H.Owned out a n

/-- The facts depend only on the registers that the function keeps. -/
theorem DriveSought.regs_only {o k : Nat → Word} {out : Memory} {z : σ}
    (h : DriveSought p lib H P M verdict cell r m s q heap t o out z) (top : k 2 = o 2)
    (cached : k 22 = o 22) (same : Keeps searchKept k o) :
    DriveSought p lib H P M verdict cell r m s q heap t k out z :=
  { h with
    run := h.run.since (c := 0) (S := []) .refl .refl (by simp) top (same 18 (by decide))
      (same 21 (by decide)) (same 25 (by decide)) (cached ▸ h.run.cached)
    regs := fun n mem => (same n mem).trans (h.regs n mem) }

set_option maxRecDepth 65536 in
/-- The program looks for a candidate if S6 is zero. It goes on if the candidate is not the tip.
Else it leaves the inner loop. -/
theorem leads_search (calls : DriveCalls p lib H P M verdict)
    (run : DriveRun p lib H P M verdict cell r m s q heap t) (held : M.holds t [] heap)
    (go : ∀ o out z, DriveSought p lib H P M verdict cell r m s q heap t o out z →
      o 22 = M.best z → M.best z ≠ 0#64 → M.best z ≠ M.tip z →
      Leads p lib ⟨coreRV64ActivateBestBase + 418#64, o, out⟩ goal)
    (stop : ∀ o out z, DriveSought p lib H P M verdict cell r m s q heap t o out z →
      M.best z = 0#64 ∨ M.tip z = M.best z →
      Leads p lib ⟨coreRV64ActivateBestBase + 1054#64, o, out⟩ goal) :
    Leads p lib ⟨coreRV64ActivateBestBase + 388#64, q, heap⟩ goal := by
  have before : PLift (DriveRun p lib H P M verdict cell r m s q heap t ∧ M.holds t [] heap) :=
    ⟨run, held⟩
  suffices test : ∀ o out z, DriveSought p lib H P M verdict cell r m s q heap t o out z →
      o 22 = M.best z → M.best z ≠ 0#64 →
      Leads p lib ⟨coreRV64ActivateBestBase + 392#64, o, out⟩ goal by
    have code' := run.act .activateBest
    have top := run.top
    have stack := run.stack
    have list := run.list
    have state := run.state
    rv_run code' 392
    refine leads_branch (fun _ => ?_) fun cached => ?_
    · rv_run code'
      refine leads_pause (known := fun e => Changes [(r 2 - 992#64, 8)] heap e) (by region) ?_
      intro m1 st1
      have slot : Part (r 2 - 992#64, 8) (r 2 - 2098160#64, 2098160) := by region
      have first : Since H [] [(r 2 - 992#64, 8)] 0 heap m1 := .changes st1
        (List.forall_mem_singleton.mpr (used_part before.down.1.used slot))
      have same1 : Frozen p heap m1 := changes_frozen st1 (List.forall_mem_singleton.mpr
        (by region : Owned p.readable p.writable 8 (r 2 - 992#64, 8)).write)
      have run1 := before.down.1.since (o := q) first same1 (List.forall_mem_singleton.mpr
        ⟨_, .tail _ (.head _), .refl⟩) rfl rfl rfl rfl before.down.1.cached
      have held1 : M.holds t [] m1 := calls.settles before.down.2 first.keeps same1 (by
        simp only [List.nil_append, List.forall_mem_singleton]
        exact fun y mem => (before.down.1.clear y mem).mono_right slot)
      have low : (Btcd.RiscV.put (Btcd.RiscV.put q 10 P.state) 1 3065524#64) 2 - 2097152#64 =
          r 2 - 2098160#64 := by
        simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte, top]
        bv_omega
      refine drive_call before.down.1.host.keep (calls.finds
        (run1.ready (by simp [Btcd.RiscV.put_apply])) held1 (by simp [Btcd.RiscV.put_apply]))
        (by simp [Btcd.RiscV.put_apply])
        fun q2 m2 z top2 saves2 same2 grows2 copy2 owned2 out => ?_
      obtain ⟨held2, found, sameTip, less⟩ := out
      rw [low] at copy2
      simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte] at top2 ⊢
      have saves : Keeps saved q2 q := fun k mem => by
        have other : k ≠ 1 ∧ k ≠ 10 := by
          simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
          omega
        rw [saves2 k mem]
        simp [Btcd.RiscV.put_apply, other]
      have old {k : Nat} (mem : k ∈ searchKept) : k ∈ saved ∧ k ≠ 10 ∧ k ≠ 22 := by
        simp only [searchKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
      have sought (o : Nat → Word) (topO : o 2 = q2 2) (cand : o 22 = q2 10)
          (sameO : Keeps searchKept o q2) :
          DriveSought p lib H P M verdict cell r m s q heap t o m2 z := by
        have regs : Keeps searchKept o q := fun k mem =>
          (sameO k mem).trans (saves k (old mem).1)
        refine ⟨run1.call (gone := []) (extra := []) same2 grows2 copy2 owned2 (by simp) (by simp)
          (topO.trans top2) (regs 18 (by decide)) (regs 21 (by decide)) (regs 25 (by decide))
          (.inr (cand.trans found)), regs, held2, sameTip, less,
          fun x own gap => grows2 x (first.owned own) gap, fun a n own gap one two => ?_,
          fun a n own gap => owned2 a n (first.owned own) gap⟩
        exact copy_trans (copy2 a n (first.owned own) (List.forall_mem_cons.mpr ⟨one, gap⟩))
          (first.copy own (List.forall_mem_singleton.mpr two))
      have code2 := (before.down.1.act.frozen (same1.trans same2)) .activateBest
      rv_run code2 392
      have now := sought (Btcd.RiscV.put q2 22 (M.best z)) (by simp [Btcd.RiscV.put_apply])
        (by simp [Btcd.RiscV.put_apply, found]) fun k mem => by
          simp [Btcd.RiscV.put_apply, (old mem).2.2]
      refine leads_branch (fun empty => ?_) fun some_ => ?_
      · exact stop _ _ z now (.inl empty)
      · exact test _ _ z now (by simp [Btcd.RiscV.put_apply]) some_
    · exact test q heap t ⟨before.down.1, fun _ _ => rfl, before.down.2, rfl, le_rfl, .refl,
        fun _ _ _ _ _ _ _ _ => rfl, fun _ _ own _ => own⟩
        (before.down.1.cached.resolve_left cached)
        (before.down.1.cached.resolve_left cached ▸ cached)
  intro o out z sought here live
  have code' := sought.run.act .activateBest
  obtain ⟨⟨chainShown, _⟩, lo, hi, atLo, atHi, last⟩ := (calls.reads sought.holds).chain
  have state := sought.run.state
  rv_run code'
  have regs (k : Nat → Word) (top : k 2 = o 2) (cached : k 22 = o 22)
      (same : Keeps searchKept k o) := sought.regs_only top cached same
  rcases last with ⟨no, eq⟩ | ⟨some_, ne, ⟨lastShown, _⟩, atTip⟩
  · refine leads_branch (fun _ => ?_) fun other => absurd eq.symm other
    exact go _ _ z (regs _ (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply])
      (by rv_keeps)) (by simpa [Btcd.RiscV.put_apply] using here) live (no ▸ live)
  · refine leads_branch (fun same => absurd same.symm ne) fun _ => ?_
    rw [show hi - 8#64 = lo + (hi - lo + 18446744073709551608#64) by bv_omega] at lastShown atTip
    rv_run code'
    refine leads_branch (fun same => ?_) fun other => ?_
    · exact stop _ _ z (regs _ (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply])
        (by rv_keeps)) (.inr same)
    · exact go _ _ z (regs _ (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply])
        (by rv_keeps)) (by simpa [Btcd.RiscV.put_apply] using here) live
        fun same => other same.symm

end BtcLean.Impl.ISA.RV64.Chain
