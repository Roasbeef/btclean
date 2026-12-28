import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveCalls
import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveStayed
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # What both loops of Core's `ActivateBestChain` on RV64 keep

  The function has an outer loop and an inner loop. Both keep the state of the node, the saved
  registers and a few words of the stack frame. This file collects these facts.

  Checked claims:
  * `DriveRun.since`: the facts stay when the program changes the scratch part of its frame, the
    stack below it, or blocks that were not in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict : Word} {s t : σ} {cs : List Word} {r q o : Nat → Word}
  {m heap out : Memory} {S : List (Word × Nat)} {c : Nat}

/-- The stack of the function and of the functions that it calls. -/
abbrev driveWhole (r : Nat → Word) : Word × Nat := (r 2 - 2098160#64, 2098160)

/-- The words at the low end of the frame that the loops only read: the addresses of the list, of
the block of the caller, of the verdict, of the flag, of the null pointer and of the order. -/
def DriveSpills (r : Nat → Word) (verdict : Word) (heap : Memory) : Prop :=
  readLE heap (r 2 - 984#64) 8 = r 12 ∧ readLE heap (r 2 - 968#64) 8 = verdict ∧
    readLE heap (r 2 - 960#64) 8 = r 2 - 905#64 ∧ readLE heap (r 2 - 952#64) 8 = r 2 - 784#64 ∧
      readLE heap (r 2 - 936#64) 8 = r 2 - 912#64

/-- The ranges that a round of a loop may write: the stack below the frame and the middle part of
the frame. -/
def driveScratch (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 2098160#64, 2097152), (r 2 - 912#64, 16), (r 2 - 880#64, 760)]

/-- The facts of both loops. The function was called with the registers `r` and the memory `m`
in the state `s`. Now the registers are `q`, the memory is `heap` and the state is `t`. -/
structure DriveRun (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : DrivePlace)
    (M : DriveModel σ) (verdict cell : Word) (r : Nat → Word) (m : Memory) (s : σ)
    (q : Nat → Word) (heap : Memory) (t : σ) : Prop where
  /-- The environment. -/
  host : Host p lib cell heap
  /-- The code. -/
  act : Linked p CoreActiveRV64.image heap
  /-- The stack pointer. -/
  top : q 2 = r 2 - 1008#64
  /-- The `Chainstate`. -/
  state : q 18 = P.state
  /-- The threads are on. -/
  threads : q 21 ≠ 0#64
  /-- The place of the list of connected blocks. -/
  list : q 25 = r 2 - 752#64
  /-- The program has no candidate, or it is the best one. -/
  cached : q 22 = 0#64 ∨ q 22 = M.best t
  /-- The registers of the caller. -/
  saved : DriveSaved cell r m heap
  /-- The addresses in the frame. -/
  spills : DriveSpills r verdict heap
  /-- The program may use the stack. -/
  stack : Owned p.readable p.writable 16 (driveWhole r)
  /-- It is in use. -/
  used : H.Owned heap (driveWhole r).1 (driveWhole r).2
  /-- It is apart from the node. -/
  clear : Outer (M.parts t) (driveWhole r)
  /-- Other bytes that were in use are the same. -/
  keeps : ∀ a n, H.Owned m a n → Outer (driveWhole r :: M.parts s) (a, n) → Copy m heap a a n
  /-- Ranges in use outside the node are still in use. -/
  owned : ∀ a n, H.Owned m a n → Outer (M.parts s) (a, n) → H.Owned heap a n
  /-- The node has got new blocks only. -/
  grows : Grows H (M.parts s) (M.parts t) m
  /-- Only writable bytes have changed. -/
  frozen : Frozen p m heap

/-- A step inside the function that changes the scratch ranges and unused memory only. -/
theorem DriveRun.since (h : DriveRun p lib H P M verdict cell r m s q heap t)
    (step : Since H [] S c heap out) (same : Frozen p heap out)
    (inside : ∀ x ∈ S, ∃ y ∈ driveScratch r, Part x y) (top : o 2 = q 2) (state : o 18 = q 18)
    (threads : o 21 = q 21) (list : o 25 = q 25) (cached : o 22 = 0#64 ∨ o 22 = M.best t) :
    DriveRun p lib H P M verdict cell r m s o out t := by
  have small : ∀ y ∈ driveScratch r, Part y (driveWhole r) := by
    simp only [driveScratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region⟩
  have still (a : Word) (n : Nat) (part : Part (a, n) (driveWhole r))
      (gap : ∀ y ∈ driveScratch r, Apart y (a, n)) : Copy heap out a a n :=
    step.copy (used_part h.used part) fun x mem =>
      have ⟨y, other, part⟩ := inside x mem
      (gap y other).mono part
  have high : Copy heap out (r 2 - 120#64) (r 2 - 120#64) 120 := still _ _ (by region) (by
    simp only [driveScratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region⟩)
  have low : Copy heap out (r 2 - 992#64) (r 2 - 992#64) 80 := still _ _ (by region) (by
    simp only [driveScratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region⟩)
  obtain ⟨one, two, three, four, five⟩ := h.spills
  refine ⟨h.host.frozen same, h.act.frozen same, top.trans h.top, state.trans h.state,
    threads ▸ h.threads, list.trans h.list, cached, h.saved.copied high, ?_, h.stack,
    step.owned h.used, h.clear, fun a n own gap => ?_,
    fun a n own gap => step.owned (h.owned a n own gap), h.grows, h.frozen.trans same⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  · have mine := h.owned a n own fun x mem => gap x (.tail _ mem)
    exact copy_trans (step.copy mine fun x mem =>
      have ⟨y, other, part⟩ := inside x mem
      (gap _ (.head _)).mono fun z hit => small y other z (part z hit)) (h.keeps a n own gap)

/-- The stack of the callees. -/
theorem DriveRun.ready (h : DriveRun p lib H P M verdict cell r m s q heap t)
    (top : o 2 = q 2) : DriveReady p H M t o heap := by
  have eq : o 2 - 2097152#64 = r 2 - 2098160#64 := by rw [top, h.top]; bv_omega
  have part : Part (r 2 - 2098160#64, 2097152) (driveWhole r) := by region
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq]
  · exact owned_front h.stack (by omega)
  · exact used_part h.used part
  · exact fun x mem => (h.clear x mem).mono_right part

end BtcLean.Impl.ISA.RV64.Chain
