import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveCalls
import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveStayed
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # Core's `ActivateBestChain` on RV64 gives one reference to a block back

  Each record of the list of connected blocks holds a reference to its block. The destructor of
  the record takes one from the counter. If this was the last reference, it drops the block. Then
  it takes one from the counter of weak references, and it gives the memory back if this was the
  last one.

  Checked claims:
  * `leads_dropRecord`: after the code, the program has one reference less.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict c : Word} {cs : List Word} {s : σ} {u : Nat → Word}
  {m : Memory} {goal : State → Prop}

set_option maxRecDepth 65536 in
/-- The destructor of a record that holds the last reference or not. It starts with the pointer to
the counter in S0. The threads of the node are on, so it uses the atomic operations. -/
theorem leads_dropRecord (host : Host p lib cell m) (act : Linked p CoreActiveRV64.image m)
    (calls : DriveCalls p lib H P M verdict) (ready : DriveReady p H M s u m)
    (held : M.holds s (c :: cs) m) (record : u 8 = c) (threads : u 21 ≠ 0#64)
    (one : u 23 = 1#64)
    (next : ∀ q heap, q 2 = u 2 → Keeps saved q u → M.holds s cs heap →
      DriveStayed p H (M.parts s) (u 2) m heap →
      Leads p lib ⟨coreRV64ActivateBestBase + 664#64, q, heap⟩ goal) :
    Leads p lib ⟨coreRV64ActivateBestBase + 964#64, u, m⟩ goal := by
  have code' := act .activateBest
  rv_run code'
  refine drive_quiet (sp := u 2) host.keep (calls.gives
    (ready.next (by simp [Btcd.RiscV.put_apply])) held
    (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply]))
    (by simp [Btcd.RiscV.put_apply]) (by simp [Btcd.RiscV.put_apply]) fun q1 m1 t top1 saves1
      grows1 stayed1 out => ?_
  obtain ⟨rfl, dying, alive⟩ := out
  simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
  have top : q1 2 = u 2 := top1
  have record1 : q1 8 = c := by rw [saves1 8 (by decide)]; simp [Btcd.RiscV.put_apply, record]
  have threads1 : q1 21 ≠ 0#64 := by
    rw [saves1 21 (by decide)]; simpa [Btcd.RiscV.put_apply] using threads
  have one1 : q1 23 = 1#64 := by rw [saves1 23 (by decide)]; simp [Btcd.RiscV.put_apply, one]
  have keeps1 : Keeps saved q1 u := fun n mem => by
    rw [saves1 n mem]
    simp only [Btcd.RiscV.put_apply]
    have : n ≠ 1 ∧ n ≠ 10 ∧ n ≠ 11 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd mem (by decide)
    simp [this]
  have code1 := (act.frozen stayed1.frozen) .activateBest
  rv_run code1
  refine leads_branch (fun last => ?_) fun more => next q1 m1 top keeps1 (alive more) stayed1
  obtain ⟨tbl, d, first, atTbl, second, atD, even⟩ := calls.dies (dying last)
  have shownC := first.shown
  have shownT := second.shown
  rv_run code1
  have call := calls.disposes (r := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q1 15 d) 10 c)
    1 3065466#64) (ready.after stayed1 grows1 (by simp [Btcd.RiscV.put_apply, top]))
    (dying last) (by simp [Btcd.RiscV.put_apply])
  rw [atTbl, atD] at call
  rw [Symbolic.even_target d even]
  refine drive_quiet (sp := u 2) host.keep call (by simp [Btcd.RiscV.put_apply])
    (by simp [Btcd.RiscV.put_apply, top]) fun q2 m2 t2 top2 saves2 grows2 stayed2 out => ?_
  obtain ⟨rfl, gone⟩ := out
  simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
  have keeps2 : Keeps saved q2 u := by
    have mine : Keeps saved (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q1 15 d) 10 c) 1
      3065466#64) u := by rv_keeps
    exact fun n mem => (saves2 n mem).trans (mine n mem)
  have top' : q2 2 = u 2 := top2
  have record2 : q2 8 = c := (keeps2 8 (by decide)).trans record
  have threads2 : q2 21 ≠ 0#64 := by rw [keeps2 21 (by decide)]; exact threads
  have one2 : q2 23 = 1#64 := (keeps2 23 (by decide)).trans one
  have stayed12 := stayed1.trans Grows.refl stayed2
  have code2 := (act.frozen stayed12.frozen) .activateBest
  rv_run code2
  refine leads_branch (fun yes => absurd yes threads) fun _ => ?_
  rv_run code2
  have call2 := calls.weakens (r := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q2 11
    18446744073709551615#64) 10 (c + 52#64)) 1 3065510#64)
    (ready.after stayed12 Grows.refl (by simp [Btcd.RiscV.put_apply, top'])) gone
      (by simp [Btcd.RiscV.put_apply])
    (by simp [Btcd.RiscV.put_apply])
  refine drive_quiet (sp := u 2) host.keep call2 (by simp [Btcd.RiscV.put_apply])
    (by simp [Btcd.RiscV.put_apply, top']) fun q3 m3 t3 top3 saves3 grows3 stayed3 out => ?_
  obtain ⟨rfl, final, live⟩ := out
  simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
  have keeps3 : Keeps saved q3 u := by
    have mine : Keeps saved (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q2 11
      18446744073709551615#64) 10 (c + 52#64)) 1 3065510#64) u := by rv_keeps
    exact fun n mem => (saves3 n mem).trans (mine n mem)
  have record3 : q3 8 = c := (keeps3 8 (by decide)).trans record
  have one3 : q3 23 = 1#64 := (keeps3 23 (by decide)).trans one
  have stayed13 := stayed12.trans Grows.refl stayed3
  have code3 := (act.frozen stayed13.frozen) .activateBest
  rv_run code3
  refine leads_branch (fun only => ?_) fun more => next q3 m3 (top3) keeps3
    (live more) stayed13
  obtain ⟨tbl', d', first', atTbl', second', atD', even'⟩ := calls.ends (final only)
  have shownC' := first'.shown
  have shownT' := second'.shown
  rv_run code3
  have call3 := calls.destroys (r := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q3 15 d') 10 c)
    1 3065494#64) (ready.after stayed13 Grows.refl (by
      simp [Btcd.RiscV.put_apply, top3])) (final only) (by simp [Btcd.RiscV.put_apply])
  rw [atTbl', atD'] at call3
  rw [Symbolic.even_target d' even']
  refine drive_quiet (sp := u 2) host.keep call3 (by simp [Btcd.RiscV.put_apply])
    (by simp [Btcd.RiscV.put_apply, top3])
    fun q4 m4 t4 top4 saves4 grows4 stayed4 out => ?_
  obtain ⟨rfl, done⟩ := out
  simp only [Btcd.RiscV.put_apply, Nat.reduceEqDiff, reduceIte]
  have keeps4 : Keeps saved q4 u := by
    have mine : Keeps saved (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q3 15 d') 10 c)
      1 3065494#64) u := by rv_keeps
    exact fun n mem => (saves4 n mem).trans (mine n mem)
  have stayed14 := stayed13.trans Grows.refl stayed4
  have code4 := (act.frozen stayed14.frozen) .activateBest
  rv_run code4 664
  exact next q4 m4 top4 keeps4 done stayed14

end BtcLean.Impl.ISA.RV64.Chain
