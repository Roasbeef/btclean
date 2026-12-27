import BtcLean.Impl.ISA.BlockImages.CoreActiveAMD64
import BtcLean.Impl.ISA.X86.Chain.Active.MainLock

/-!
  # The active chain state of Core on x86-64

  Checked claims:
  * `leads_activeState`: `ChainstateManager::ActiveChainstate` returns the pointer to the active
    `Chainstate`. It takes and releases the lock `cs_main`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (changes_copy changes_frozen fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs t x : Word} {r u : Nat → Word} {m heap : Memory}
  {f g : Flags}

/-- What the function may change. -/
abbrev activeStateParts (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 4152#64, 4152), (mainLock, 40)]

/-- The code, the changes and the saved registers. -/
private def StateSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  Linked p CoreActiveAMD64.image heap ∧ Changes (activeStateParts r) m heap ∧
    readLE heap (r 4) 8 = readLE m (r 4) 8 ∧ readLE heap (r 4 - 8#64) 8 = r 5 ∧
      readLE heap (r 4 - 16#64) 8 = r 3 ∧
        readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a call of the thread library. -/
private theorem StateSaved.called {mid : Memory} (saved : StateSaved p fs r m mid)
    (host : Host p lib fs) (lock : MainLock p lib)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152))
    (gap : Apart (r 4 - 4152#64, 4160) (mainLock, 40))
    (step : Changes [(mainLock, 40), (r 4 - 4144#64, 4104)] mid heap) :
    StateSaved p fs r m heap := by
  obtain ⟨code, changes, back, s5, s3, sg⟩ := saved
  have own := lock.own
  have mine : RV64.Span (writes p) (r 4 - 4144#64) 4104 := by region
  have same : Frozen (user p) mid heap := changes_frozen (p := user p) step
    (List.forall_mem_cons.mpr ⟨own.write, List.forall_mem_singleton.mpr mine⟩)
  have guard := fixed_copy (p := user p) same host.guardFixed
  have frame : Copy mid heap (r 4 - 32#64) (r 4 - 32#64) 40 := changes_copy step
    (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
  refine ⟨code.frozen same, changes.trans (step.parts ?_), by x_fact, by x_fact, by x_fact,
    by x_fact⟩
  exact List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), .refl⟩, List.forall_mem_singleton.mpr
    ⟨_, .head _, by region⟩⟩

/-- The end of the function. -/
private abbrev StateEnd (r : Nat → Word) (f : Flags) (m : Memory) (fs x : Word) : State → Prop :=
  Returned saved ⟨coreAMD64ActiveStateBase, r, f, m, fs⟩ (activeStateParts r) fun q _ => q 0 = x

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem state_exit (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)) (top : Shown (reads p) 8 (r 4, 8))
    (saved : StateSaved p fs r m heap) (u4 : u 4 = r 4 - 40#64) (u3 : u 3 = x)
    (kept : Keeps [12, 13, 14, 15] u r) (df : Forward u) :
    Leads p lib ⟨coreAMD64ActiveStateBase + 83#64, u, g, heap, fs⟩ (StateEnd r f m fs x) := by
  obtain ⟨code, changes, back, s5, s3, sg⟩ := saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .activeState
  x_run code'
  x_run code'
  exact leads_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) changes (by x_fact)

set_option maxRecDepth 65536 in
/-- The program has the lock if there are threads. It reads the pointer and releases the lock. -/
private theorem state_read (host : Host p lib fs) (lock : MainLock p lib)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)) (top : Shown (reads p) 8 (r 4, 8))
    (gap : Apart (r 4 - 4152#64, 4160) (mainLock, 40))
    (shown : Shown (reads p) 8 (r 7 + 16#64, 8)) (value : readLE heap (r 7 + 16#64) 8 = x)
    (some : x ≠ 0#64) (saved : StateSaved p fs r m heap) (u4 : u 4 = r 4 - 40#64)
    (u3 : u 3 = r 7) (u5 : u 5 = t) (kept : Keeps [12, 13, 14, 15] u r) (df : Forward u) :
    Leads p lib ⟨coreAMD64ActiveStateBase + 57#64, u, g, heap, fs⟩ (StateEnd r f m fs x) := by
  have ⟨code, _⟩ := id saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨threads, threadsFixed, own, cover⟩ := lock
  have code' := code .activeState
  x_run code' 66
  rw [ite_eq_right some]
  x_run code' 71 83
  refine leads_branch (fun none => ?_) fun more => ?_
  · exact state_exit host link stack top saved (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
  · x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 48#64, 8)] heap e ∧
      readLE e (r 4 - 48#64) 8 = 4135539#64) ⟨by region, by x_fact⟩ ?_
    clear code code'
    rintro e ⟨push, ret⟩
    have code := saved.1.frozen (changes_frozen (p := user p) push (by simpa using by region))
    have far : Apart (r 4 - 4144#64, 4104) (mainLock, 40) := gap.mono (by region)
    x_call (leads_mutex cover (at_ := .inr rfl)) with v out step v0
    have total : Changes [(mainLock, 40), (r 4 - 4144#64, 4104)] heap out :=
      (push.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩)).trans
        (step.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr
          ⟨_, .tail _ (.head _), by region⟩⟩))
    exact state_exit host link stack top (saved.called host lock stack gap total) (by x_fact)
      (by x_fact) (by x_keeps) (by x_fact)

set_option maxRecDepth 65536 in
/-- `ActiveChainstate` for the `ChainstateManager` at RDI. -/
theorem leads_activeState (host : Host p lib fs) (code : Linked p CoreActiveAMD64.image m)
    (lock : MainLock p lib) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)) (top : Shown (reads p) 8 (r 4, 8))
    (gap : Apart (r 4 - 4152#64, 4160) (mainLock, 40))
    (shown : Shown (reads p) 8 (r 7 + 16#64, 8))
    (one : Apart (r 4 - 4152#64, 4160) (r 7 + 16#64, 8))
    (two : Apart (mainLock, 40) (r 7 + 16#64, 8)) (value : readLE m (r 7 + 16#64) 8 = x)
    (some : x ≠ 0#64) :
    Leads p lib ⟨coreAMD64ActiveStateBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ActiveStateBase, r, f, m, fs⟩ (activeStateParts r) fun q _ =>
        q 0 = x) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨threads, threadsFixed, own, cover⟩ := lock
  obtain ⟨t, active⟩ : ∃ t, readLE m 16514432#64 8 = t := ⟨_, rfl⟩
  have code' := code .activeState
  x_run code' 41 57
  refine leads_pause (known := fun e => Changes [(r 4 - 40#64, 40)] m e ∧
    StateSaved p fs r m e) ⟨by region, by assumption, by region, by x_fact, by x_fact, by x_fact,
      by x_fact⟩ ?_
  clear code code'
  rintro e ⟨stores, saved⟩
  have read {h : Memory} (saved : StateSaved p fs r m h) : readLE h (r 7 + 16#64) 8 = x := by
    have copy : Copy m h (r 7 + 16#64) (r 7 + 16#64) 8 := changes_copy saved.2.1
      (List.forall_mem_cons.mpr ⟨one.mono (.head (by decide)), List.forall_mem_singleton.mpr two⟩)
    x_fact
  refine leads_branch (fun none => ?_) fun more => ?_
  · exact state_read host lock link stack top gap shown (read saved) some saved (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
  · have ⟨code, _⟩ := id saved
    have code' := code .activeState
    x_run code'
    refine leads_pause (known := fun h => Changes [(r 4 - 48#64, 8)] e h ∧
      readLE h (r 4 - 48#64) 8 = 4135509#64) ⟨by region, by x_fact⟩ ?_
    clear code code'
    rintro h ⟨push, ret⟩
    have code := saved.1.frozen (changes_frozen (p := user p) push (by simpa using by region))
    have far : Apart (r 4 - 4144#64, 4104) (mainLock, 40) := gap.mono (by region)
    x_call (leads_mutex cover (at_ := .inl rfl)) with v out step v0
    have total : Changes [(mainLock, 40), (r 4 - 4144#64, 4104)] e out :=
      (push.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩)).trans
        (step.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_singleton.mpr
          ⟨_, .tail _ (.head _), by region⟩⟩))
    replace saved := saved.called host lock stack gap total
    have code' := code .activeState
    x_run code' 57
    rw [ite_eq_left v0]
    exact state_read (t := t) host lock link stack top gap shown (read saved) some saved (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
