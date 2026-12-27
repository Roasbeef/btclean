import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Active.MainLock

/-!
  # The active chain state of Core on RV64

  Checked claims:
  * `leads_activeState`: `ChainstateManager::ActiveChainstate` returns the pointer to the active
    `Chainstate`. It takes and releases the lock `cs_main`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell f g x : Word} {r u : Nat → Word}
  {m mid heap : Memory}

/-- The program adds a negative number to make its frame. -/
private theorem frame_top : x + 18446744073709551568#64 = x - 48#64 := by bv_decide

/-- What the function may change. -/
abbrev activeStateParts (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 4144#64, 4144), (mainLock, 40)]

/-- The host, the code, the lock and the saved registers. -/
private def StateSaved (p : Permissions) (lib : Library) (cell f g : Word) (r : Nat → Word)
    (m heap : Memory) : Prop :=
  Host p lib cell heap ∧ Linked p CoreActiveRV64.image heap ∧ MainLock p lib f g heap ∧
    Changes (activeStateParts r) m heap ∧ readLE heap (r 2 - 8#64) 8 = r 1 ∧
      readLE heap (r 2 - 16#64) 8 = r 8 ∧ readLE heap (r 2 - 24#64) 8 = r 9 ∧
        readLE heap (r 2 - 32#64) 8 = r 18 ∧ readLE heap (r 2 - 40#64) 8 = readLE heap cell 8

/-- They survive a call of the thread library. -/
private theorem StateSaved.called (saved : StateSaved p lib cell f g r m mid)
    (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (gap : Apart (r 2 - 4144#64, 4144) (mainLock, 40))
    (step : Changes [(mainLock, 40), (r 2 - 48#64 - 4096#64, 4096)] mid heap) :
    StateSaved p lib cell f g r m heap := by
  obtain ⟨host, code, lock, changes, s1, s8, s9, s18, sg⟩ := saved
  have own := lock.own
  have mine : Span p.writable (r 2 - 48#64 - 4096#64) 4096 := by region
  have same : Frozen p mid heap := changes_frozen step (List.forall_mem_cons.mpr
    ⟨own.write, List.forall_mem_singleton.mpr mine⟩)
  have guard : Copy mid heap cell cell 8 := fixed_copy same host.guardFixed
  have frame : Copy mid heap (r 2 - 48#64) (r 2 - 48#64) 48 := changes_copy step
    (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
  refine ⟨host.frozen same, code.frozen same, lock.frozen same, changes.trans (step.parts ?_),
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  exact List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), .refl⟩, List.forall_mem_singleton.mpr
    ⟨_, .head _, by region⟩⟩

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem state_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (saved : StateSaved p lib cell f g r m heap) (u2 : u 2 = r 2 - 48#64) (u8 : u 8 = x)
    (u9 : u 9 = cell) (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64ActiveStateBase + 84#64, u, heap⟩
      (Returned ⟨coreRV64ActiveStateBase, r, m⟩ (activeStateParts r) fun q _ => q 10 = x) := by
  obtain ⟨host, code, _, changes, s1, s8, s9, s18, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .activeState
  rv_run code'
  rv_run code'
  exact leads_back link rfl (by rv_fact) (by rv_keeps) changes (by rv_fact)

set_option maxRecDepth 65536 in
/-- The program has the lock if there are threads. It reads the pointer and releases the lock. -/
private theorem state_read (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (gap : Apart (r 2 - 4144#64, 4144) (mainLock, 40))
    (shown : Shown p.readable 8 (r 10 + 16#64, 8)) (value : readLE heap (r 10 + 16#64) 8 = x)
    (some : x ≠ 0#64) (saved : StateSaved p lib cell f g r m heap) (u2 : u 2 = r 2 - 48#64)
    (u8 : u 8 = r 10) (u9 : u 9 = cell)
    (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64ActiveStateBase + 58#64, u, heap⟩
      (Returned ⟨coreRV64ActiveStateBase, r, m⟩ (activeStateParts r) fun q _ => q 10 = x) := by
  have ⟨host, code, lock, _⟩ := saved
  have keep := host.keep
  have ⟨threads, threadsFixed, place, placeFixed, placeValue, take, takeFixed, takeValue, takeEven,
    leave, leaveFixed, leaveValue, leaveEven, own, cover⟩ := lock
  have code' := code .activeState
  rv_run code' 62
  rw [ite_eq_right some]
  rv_run code' 66 84
  refine leads_branch (fun none => ?_) fun more => ?_
  · exact state_exit link stack saved (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  · rv_run code' 84
    rw [Symbolic.even_target _ leaveEven]
    have far : Apart (r 2 - 48#64 - 4096#64, 4096) (mainLock, 40) := by region
    rv_call (leads_mutex cover (at_ := .inr rfl)) with v heap1 step v10
    have code' := code .activeState
    exact state_exit link stack (saved.called stack gap step) (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_keeps)

set_option maxRecDepth 65536 in
/-- `ActiveChainstate` for the `ChainstateManager` at A0. -/
theorem leads_activeState (host : Host p lib cell m) (code : Linked p CoreActiveRV64.image m)
    (lock : MainLock p lib f g m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (gap : Apart (r 2 - 4144#64, 4144) (mainLock, 40))
    (shown : Shown p.readable 8 (r 10 + 16#64, 8))
    (one : Apart (r 2 - 4144#64, 4144) (r 10 + 16#64, 8))
    (two : Apart (mainLock, 40) (r 10 + 16#64, 8)) (value : readLE m (r 10 + 16#64) 8 = x)
    (some : x ≠ 0#64) :
    Leads p lib ⟨coreRV64ActiveStateBase, r, m⟩
      (Returned ⟨coreRV64ActiveStateBase, r, m⟩ (activeStateParts r) fun q _ => q 10 = x) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨threads, threadsFixed, place, placeFixed, placeValue, take, takeFixed, takeValue, takeEven,
    leave, leaveFixed, leaveValue, leaveEven, own, cover⟩ := lock
  obtain ⟨t, active⟩ : ∃ t, readLE m 13659328#64 8 = t := ⟨_, rfl⟩
  have start := fun _ : Unit => And.intro host (And.intro code lock)
  have code' := code .activeState
  rv_run code' 58 38
  refine leads_pause (known := fun heap => Changes [(r 2 - 48#64, 48)] m heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
      readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
        readLE heap (r 2 - 40#64) 8 = readLE m cell 8) ⟨by region, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro heap ⟨step, s1, s8, s9, s18, sg⟩
  have mine : Span p.writable (r 2 - 48#64) 48 := by region
  have same : Frozen p m heap := changes_frozen step (List.forall_mem_singleton.mpr mine)
  have saved : StateSaved p lib cell f g r m heap := by
    have guard : Copy m heap cell cell 8 := fixed_copy same guardFixed
    obtain ⟨host, code, lock⟩ := start ()
    exact ⟨host.frozen same, code.frozen same, lock.frozen same,
      step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩), s1, s8, s9, s18,
      by rv_fact⟩
  have read {e : Memory} (saved : StateSaved p lib cell f g r m e) :
      readLE e (r 10 + 16#64) 8 = x := by
    have copy : Copy m e (r 10 + 16#64) (r 10 + 16#64) 8 := changes_copy saved.2.2.2.1
      (List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩)
    rv_fact
  refine leads_branch (fun none => ?_) fun more => ?_
  · exact state_read link stack gap shown (read saved) some saved (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_keeps)
  · have ⟨host, code, lock, _⟩ := saved
    have ⟨threads, threadsFixed, place, placeFixed, placeValue, take, takeFixed, takeValue,
      takeEven, leave, leaveFixed, leaveValue, leaveEven, own, cover⟩ := lock
    have code' := code .activeState
    rv_run code'
    rw [Symbolic.even_target _ takeEven]
    have far : Apart (r 2 - 48#64 - 4096#64, 4096) (mainLock, 40) := by region
    rv_call (leads_mutex cover (at_ := .inl rfl)) with v heap1 step v10
    rw [frame_top] at step
    have saved := saved.called stack gap step
    have code' := code .activeState
    rv_run code' 58
    exact state_read link stack gap shown (read saved) some saved (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
