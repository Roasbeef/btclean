import BtcLean.Impl.ISA.RV64.CacheLookupScan

/-!
  # A lookup in Core's signature cache on RV64

  This is the proof about the machine code of SignatureCache::Get. The caller
  asks for one entry and may allow the code to mark it.

  Checked claims:
  * The function returns to its caller with zero or one.
  * It returns one only if the table has the entry.
  * It changes its stack block, the lock and the marks. It changes no entry.
-/

namespace BtcLean.Impl.ISA.RV64.CacheLookup

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (saved_all aligned_add)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots Foreign)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard x y b : Word}
  {base m : Memory} {r : Nat → Word} {t : State} {lib : Library} {post : State → Prop}

/-- The return of a lookup with the result `b`. -/
structure Closed (sp : Word) (T : CacheTable) (base : Memory) (r : Nat → Word) (b : Word)
    (u : State) : Prop where
  /-- The caller continues with its registers. -/
  site : CallSite (sp + 176#64) r (r 1) u
  /-- The result. -/
  result : u.regs 10 = b
  /-- Only the stack block, the lock and the marks have changed. -/
  mem : Changes (spots sp [frame.zone] ++ T.quiet) base u.mem

/-- The code releases the lock. -/
theorem unlock (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (found r T I sp cell b x y) 502#64 t)
    (next : ∀ u, At p sp T I cell guard base r (found r T I sp cell b x y) 518#64 u →
      Served p lib post u) : Served p lib post t := by
  have env := h.env (h.world.linked .get)
  have even := h.world.even.2.2
  have slot := h.world.unlockSlot
  have arrive : CheckedArrives p t (fun u =>
      At p sp T I cell guard base r (found r T I sp cell b x y) 518#64 u ∨
      Calling sp (found r T I sp cell b x y) t.mem I.unlock (here + 518#64) u ∧
        u.regs 10 = T.lock.1) := by
    have point := h.point
    have keepH := h
    rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
    have r19 : q 19 = I.threads := kept 19 (by decide)
    have r20 : q 20 = T.place + 304#64 := kept 20 (by decide)
    have load : DataAccess p.readable (here + 10018130#64) 8 := ⟨by decide, slot.area.1⟩
    have value : readLE mem (here + 10018130#64) 8 = I.unlock := slot.at_
    rv_window code ex
    simp only [r19, beq_iff_eq]
    by_cases none : I.threads = 0
    · rw [ite_eq_left none]
      exact ⟨_, .refl, .inl { keepH with pc := rfl, top := top, live := by rv_saved kept }⟩
    · rw [ite_eq_right none]
      rv_window code ex
      simp only [BitVec.reduceNeg, BitVec.reduceAdd, r20, value]
      exact ⟨load, _, .refl, .inr ⟨⟨even, rfl, rfl, top, by rv_saved kept⟩, rfl⟩⟩
  obtain ⟨u, path, done | ⟨call, a0⟩⟩ := arrive
  · exact .code path (next u done)
  · exact .code path (h.world.locking srv (by decide) (.inr (.inr rfl)) call (by decide) a0
      fun v site keep _ => next v (h.next quiet_moving site keep (by decide) (by simp)))

/-- The stack guard is intact and the function returns. -/
theorem leave (h : At p sp T I cell guard base r (found r T I sp cell b x y) 518#64 t)
    (even : r 1 &&& ~~~1 = r 1) : ∃ u, CheckedTrace p t u ∧ Closed sp T base r b u := by
  have env := h.env (h.world.linked .get)
  have open_ := h.world.guardCell.area
  have value := h.world.guardCell.at_
  have round := h.world.round
  have point := h.point
  have held := h.kept
  have keep := h.mem
  rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
  have r8 : q 8 = b := kept 8 (by decide)
  have r22 : q 22 = cell := kept 22 (by decide)
  have stored : readLE mem (sp + 72#64) 8 = guard := held.guard
  replace value : readLE mem cell 8 = guard := value
  change CheckedArrives p _ _
  rv_block code
  rw [top]
  refine ⟨(env.get (o := 72#64) (n := 8) (by decide)), by rw [r22]; exact ⟨round, open_.1⟩, ?_⟩
  rw [r22, value, show sp + 72 = sp + 72#64 from rfl, stored]
  simp (config := { decide := true }) only [BitVec.xor_self, ↓reduceIte, BitVec.reduceAdd]
  rv_block code
  rw [top]
  iterate 11 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25]) :
      q j = r j := by
    rw [kept j mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    simp [found, ready, live, no]
  refine ⟨_, .refl, ⟨(congrArg (· &&& ~~~1) ra).trans even, rfl, saved_all.mpr ?_⟩, r8, keep⟩
  simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

/-- `SignatureCache::Get` returns zero or one. It returns one only if the table
has the entry. The caller has a lock that no other thread holds. -/
theorem get (srv : Serves lib p T I) (w : World p routine.zone sp T I cell guard m)
    (top : r 2 = sp + 176#64) (place : r 10 = T.place) (even : r 1 &&& ~~~1 = r 1)
    (entry : Foreign p.readable routine.zone sp (r 11) 32) (still : Clear T.quiet (r 11) 32)
    (next : ∀ u b, b = 0 ∨ b = 1 ∧ T.Contains m (argument m (r 11) 32#64) →
      Closed sp T m r b u → Served p lib post u) : Served p lib post ⟨here, r, m⟩ := by
  have start {off : Word} {t : State}
      (pt : Point routine sp (framed m sp guard r) [] (live r T I cell) off t) :
      At p sp T I cell guard m r (live r T I cell) off t :=
    Body.start (F := frame) w pt (framed_changes m sp guard r) (by decide)
      (framed_kept m sp guard r)
  have locked (t : State) (h : At p sp T I cell guard m r (live r T I cell) 96#64 t) :
      Served p lib post t := by
    obtain ⟨u, path, ready, locs, -⟩ := places h entry.1
    have first : At p sp T I cell guard m r (scan r T I sp cell 0 I.read) 464#64 u := by
      refine { ready with live := fun j mem => (ready.live j mem).trans ?_ }
      by_cases nine : j = 9
      · subst nine; simp [scan, CacheLookup.ready, word]
      · by_cases eighteen : j = 18
        · subst eighteen; rfl
        · simp only [scan, nine, eighteen, ↓reduceIte]
    refine .code path (scanAll srv entry still (fun u b x y sound h => ?_) 7 0 (by decide) first
      locs)
    refine unlock srv h fun v h => ?_
    obtain ⟨w, path, closed⟩ := leave h even
    exact .code path (next w b sound closed)
  obtain ⟨t, path, ⟨-, pt⟩ | ⟨-, pt⟩⟩ := enter w top place
  · exact .code path (locked t (start pt))
  · exact .code path (lock srv (start pt) fun u h => locked u h)

end BtcLean.Impl.ISA.RV64.CacheLookup
