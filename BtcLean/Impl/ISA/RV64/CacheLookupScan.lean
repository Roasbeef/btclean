import BtcLean.Impl.ISA.Core.CacheIndex
import BtcLean.Impl.ISA.RV64.CacheLookupPlaces

/-!
  # The comparisons of a lookup in Core's signature cache on RV64

  SignatureCache::Get compares the entry with the eight places. When it finds
  the entry it may mark the place.

  Checked claims:
  * The result is one only if the table has the entry.
  * The comparisons and the mark change no entry.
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
open Eval.WitnessHash (saved_all aligned_add)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots Foreign)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard x y b : Word}
  {base : Memory} {r : Nat → Word} {t : State} {lib : Library} {post : State → Prop}

/-- The live registers in front of comparison `k`. S1 addresses its place and
S2 has any value. -/
def scan (g : Nat → Word) (T : CacheTable) (I : CacheImports) (sp cell : Word) (k : Nat)
    (x : Word) : Nat → Word :=
  fun j => if j = 9 then sp + 40#64 + word (4 * k) else if j = 18 then x
    else ready g T I sp cell j

/-- The live registers behind the comparisons. S0 is the result. -/
def found (g : Nat → Word) (T : CacheTable) (I : CacheImports) (sp cell b x y : Word) :
    Nat → Word :=
  fun j => if j = 8 then b else if j = 9 then y else if j = 18 then x
    else ready g T I sp cell j

/-- One comparison passes the address of an entry and the wanted entry. -/
theorem compareSite {k : Nat} (h : At p sp T I cell guard base r (scan r T I sp cell k x) 464#64 t)
    (lt : k < 8) (locs : Locs T.size (sp + 40#64) 8 t.mem) :
    ∃ i < T.size, CheckedArrives p t (fun u =>
      Calling sp (scan r T I sp cell k (word i)) t.mem CacheTableCode.compare.base (here + 492#64) u
        ∧ u.regs 10 = T.slot i ∧ u.regs 11 = r 11 ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .get)
  have point := h.point
  have small := h.world.layout.small
  rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
  have inside := locs k lt
  have shape : sp + 40#64 + word (4 * k) = sp + (40#64 + word (4 * k)) := BitVec.add_assoc ..
  rw [shape] at inside
  obtain ⟨v, value⟩ : ∃ v, readLE mem (sp + (40#64 + word (4 * k))) 4 = v := ⟨_, rfl⟩
  replace inside : v.toNat < T.size := by rw [← value]; exact inside
  refine ⟨_, inside, ?_⟩
  have r8 : q 8 = r 11 := kept 8 (by decide)
  have r9 : q 9 = sp + (40#64 + word (4 * k)) := (kept 9 (by decide)).trans shape
  have r24 : q 24 = T.slots := kept 24 (by decide)
  have load : DataAccess p.readable (sp + (40#64 + word (4 * k))) 4 :=
    env.get ((by decide : ∀ k < 8, Slot routine (40#64 + word (4 * k)) 4) k lt)
  have back : word v.toNat = v := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rv_window code ex
  simp only [r9, value, Core.CacheIndex.index (inside.trans small),
    Core.CacheIndex.slot (inside.trans small)]
  refine ⟨load, _, .refl, ⟨rfl, rfl, rfl, top, ?_⟩, ?_, r8, rfl⟩
  · rw [back]
    rv_writes kept with [put_apply, scan]
  · change word _ + q 24 = _
    rw [r24, BitVec.add_comm]

/-- After a different entry the code goes to the next place. -/
theorem missStep {k : Nat} (h : At p sp T I cell guard base r (scan r T I sp cell k x) 492#64 t)
    (lt : k < 8) (differs : t.regs 10 ≠ 0) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      (k + 1 < 8 ∧ At p sp T I cell guard base r (scan r T I sp cell (k + 1) x) 464#64 u ∨
        ∃ y, At p sp T I cell guard base r (found r T I sp cell 0 x y) 502#64 u)) := by
  have env := h.env (h.world.linked .get)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
  replace differs : q 10 ≠ 0 := differs
  have r9 : q 9 = sp + 40#64 + word (4 * k) := kept 9 (by decide)
  have r25 : q 25 = sp + 72#64 := kept 25 (by decide)
  have up : q 9 + 4 = sp + 40#64 + word (4 * (k + 1)) := by
    rw [r9, BitVec.add_assoc _ _ 4, Nat.mul_succ, word, word, BitVec.ofNat_add]; rfl
  rv_window code ex
  simp only [beq_iff_eq, differs, ↓reduceIte]
  rv_window code ex
  simp only [up, r25, bne_iff_ne]
  have ends (j : Nat) (few : j < 8) : sp + 72#64 ≠ sp + 40#64 + word (4 * j) := by
    rw [BitVec.add_assoc]
    intro eq
    exact (by decide : ∀ j < 8, 72#64 ≠ 40#64 + word (4 * j)) j few ((BitVec.add_right_inj _).mp eq)
  by_cases last : k + 1 < 8
  · rw [ite_eq_left (ends _ last)]
    exact ⟨_, .refl, rfl, .inl ⟨last, { keepH with
      pc := rfl
      top := top
      live := by rv_writes kept with [put_apply, scan] }⟩⟩
  · have eight : k + 1 = 8 := by omega
    have same : sp + 72#64 = sp + 40#64 + word (4 * (k + 1)) := by
      rw [eight, BitVec.add_assoc]; rfl
    rw [ite_eq_right (not_not.mpr same)]
    rv_block code 502
    exact ⟨_, .refl, rfl, .inr ⟨sp + (40#64 + word (4 * (k + 1))), { keepH with
      pc := rfl
      top := top
      live := by
        rv_writes kept with [put_apply, found, scan] }⟩⟩

/-- After an equal entry the result is one. The code may mark the place. -/
theorem hitStep (srv : Serves lib p T I) {i k : Nat}
    (h : At p sp T I cell guard base r (scan r T I sp cell k (word i)) 492#64 t)
    (lt : i < T.size) (same : t.regs 10 = 0)
    (next : ∀ u x y, At p sp T I cell guard base r (found r T I sp cell 1 x y) 502#64 u →
      Served p lib post u) : Served p lib post t := by
  have env := h.env (h.world.linked .get)
  have small := h.world.layout.small
  have marksAt := h.world.fields.marksAt
  have marks := h.world.load 240#64 8 (by decide) (by decide)
  have arrive : CheckedArrives p t (fun u =>
      (∃ y, At p sp T I cell guard base r (found r T I sp cell 1 (word i) y) 502#64 u) ∨
      Calling sp (scan r T I sp cell k (word (i / 8))) t.mem CacheTableCode.fetchOr.base
        (here + 600#64) u ∧ u.regs 10 = T.marks + word (i / 8)) := by
    have point := h.point
    have keepH := h
    rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
    replace same : q 10 = 0 := same
    have r23 : q 23 = r 12 := kept 23 (by decide)
    have r21 : q 21 = T.place := kept 21 (by decide)
    have r18 : q 18 = word i := kept 18 (by decide)
    replace marksAt : readLE mem (T.place + 240) 8 = T.marks := marksAt
    rv_window code ex
    simp (config := { decide := true }) only [same, ↓reduceIte]
    rv_window code ex
    simp only [r23, bne_iff_ne]
    by_cases erase : r 12 = 0
    · rw [ite_eq_right (not_not.mpr erase)]
      rv_window code ex
      exact ⟨_, .refl, .inl ⟨q 9, { keepH with
        pc := rfl
        top := top
        live := by rv_writes kept with [put_apply, found, scan] }⟩⟩
    · rw [ite_eq_left erase]
      rv_window code ex
      simp only [r21, r18, marksAt, Core.CacheIndex.mark (lt.trans small)]
      refine ⟨marks, _, .refl, .inr ⟨⟨rfl, rfl, rfl, top, ?_⟩, rfl⟩⟩
      rv_writes kept with [put_apply, scan]
  obtain ⟨u, path, ⟨y, done⟩ | ⟨call, target⟩⟩ := arrive
  · exact .code path (next u _ y done)
  refine .code path (h.world.marking srv (by decide) (by simp) call (by decide)
    (target ▸ CacheTable.mark_part h.world.layout lt) fun v site keep => ?_)
  have h2 := h.next quiet_moving site keep (by decide) (by simp)
  have env2 := h2.env (h2.world.linked .get)
  have more : CheckedArrives p v (fun w => ∃ y, At p sp T I cell guard base r
      (found r T I sp cell 1 (word (i / 8)) y) 502#64 w) := by
    have point := h2.point
    have keepH := h2
    rv_tap_open point env2 v here coreRV64SignatureCacheGet as q mem top kept change code ex
    rv_window code ex
    exact ⟨_, .refl, q 9, { keepH with
      pc := rfl
      top := top
      live := by rv_writes kept with [put_apply, found, scan] }⟩
  obtain ⟨w, path2, y, done⟩ := more
  exact .code path2 (next w _ y done)

/-- One comparison ends the search or goes to the next place. -/
private theorem round (srv : Serves lib p T I) (entry : Foreign p.readable frame.zone sp (r 11) 32)
    (still : Clear T.quiet (r 11) 32)
    (next : ∀ u b x y, b = 0 ∨ b = 1 ∧ T.Contains base (argument base (r 11) 32#64) →
      At p sp T I cell guard base r (found r T I sp cell b x y) 502#64 u → Served p lib post u)
    {k : Nat} (h : At p sp T I cell guard base r (scan r T I sp cell k x) 464#64 t) (lt : k < 8)
    (locs : Locs T.size (sp + 40#64) 8 t.mem)
    (again : ∀ u x, k + 1 < 8 →
      At p sp T I cell guard base r (scan r T I sp cell (k + 1) x) 464#64 u →
      Locs T.size (sp + 40#64) 8 u.mem → Served p lib post u) : Served p lib post t := by
  obtain ⟨i, inside, u, path, call, a0, a1, a2⟩ := compareSite h lt locs
  have layout := h.world.layout
  have slot := h.world.slot inside
  have under : StackBlock.Within frame.zone [low] := by decide
  refine .code path (h.world.compare srv under call (by decide) a0 a1 a2 (by decide)
    ⟨slot.1, away slot.2.2 under⟩ ⟨entry.1, away entry.2 under⟩ fun v site keep same => ?_)
  have h2 := h.write quiet_moving site keep (by decide)
  by_cases zero : v.regs 10 = 0
  · refine hitStep srv h2 inside zero fun w x y done => next w 1 x y (.inr ⟨rfl, ?_⟩) done
    have outer : ∀ {a : Word} {n : Nat}, StackBlock.Away frame.zone sp a n → Clear T.quiet a n →
        Clear (spots sp [frame.zone] ++ T.quiet) a n := fun away quiet q mem =>
      (List.mem_append.mp mem).elim (away.clear (by decide) q) (quiet q)
    rw [← h.mem.argument (len := 32#64) (outer entry.2 still)]
    exact CacheTable.Contains.before ⟨i, inside, same.mp zero⟩ layout h.mem
      (outer (h.world.own T.slotRange (by simp)).2.2 layout.quietSlots)
  · obtain ⟨w, path, mem, ⟨more, go⟩ | ⟨y, done⟩⟩ := missStep h2 lt zero
    · refine .code path (again w _ more go ?_)
      rw [mem]
      exact locs.after keep (StackBlock.clearSpot sp 40#64 32 (by decide))
    · exact .code path (next w 0 _ y (.inl rfl) done)

/-- The comparisons end with the result. If it is one, the table has the
entry. -/
theorem scanAll (srv : Serves lib p T I) (entry : Foreign p.readable frame.zone sp (r 11) 32)
    (still : Clear T.quiet (r 11) 32)
    (next : ∀ u b x y, b = 0 ∨ b = 1 ∧ T.Contains base (argument base (r 11) 32#64) →
      At p sp T I cell guard base r (found r T I sp cell b x y) 502#64 u → Served p lib post u)
    (n k : Nat) (size : k + (n + 1) = 8)
    (h : At p sp T I cell guard base r (scan r T I sp cell k x) 464#64 t)
    (locs : Locs T.size (sp + 40#64) 8 t.mem) : Served p lib post t := by
  induction n generalizing k x t with
  | zero =>
    refine round srv entry still next h (by omega) locs fun u x more same => ?_
    omega
  | succ n ih =>
    exact round srv entry still next h (by omega) locs fun u x _ go keep =>
      ih (k + 1) (by omega) go keep

end BtcLean.Impl.ISA.RV64.CacheLookup
