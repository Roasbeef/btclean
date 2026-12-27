import BtcLean.Impl.ISA.Core.CacheIndex
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CacheInsertHeld

/-!
  # The search in the insertion into Core's signature cache on RV64

  The code first looks whether the table already has the entry at one of its
  places.

  Checked claims:
  * The search changes no entry and ends at one of two places in the code.
  * For a known entry the code clears the mark and sets the age.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open Eval.WitnessHash (codeAway saved_all)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The registers that the insertion sets before its loops. -/
def Fixed (sp : Word) (f : Nat → Word) : Prop :=
  f 18 = sp + 168#64 ∧ f 21 = sp + 136#64 ∧ f 27 = sp + 324#64

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r f : Nat → Word} {t : State} {lib : Library} {post : State → Prop}
  {P : List UInt8 → Prop} {k i : Nat}

/-- A comparison passes the address of an entry and the new entry. -/
theorem scanSite (h : At p sp T I cell guard base r (live r f T sp cell) 464#64 t) (lt : k < 8)
    (locs : Locs T.size (sp + 136#64) 8 t.mem) (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (index : f 22 = sp + (136#64 + word (4 * k))) :
    ∃ i < T.size, CheckedArrives p t (fun u => ∃ f, Fixed sp f ∧ f 24 = T.slots ∧
      f 22 = sp + (136#64 + word (4 * k)) ∧ f 23 = word i ∧ f 19 = word i ∧
      Calling sp (live r f T sp cell) t.mem CacheTableCode.compare.base (here + 496#64) u ∧
        u.regs 10 = T.slot i ∧ u.regs 11 = sp + 320#64 ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have small := h.world.layout.small
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  have inside := locs k lt
  rw [BitVec.add_assoc] at inside
  replace inside : (readLE mem (sp + (136#64 + word (4 * k))) 4).toNat < T.size := inside
  have load := env.get ((by decide : ∀ k < 8, Slot routine (136#64 + word (4 * k)) 4) k lt)
  refine ⟨_, inside, ?_⟩
  have r8 : q 8 = sp + 320#64 := kept 8 (by decide)
  have r22 : q 22 = sp + (136#64 + word (4 * k)) := (kept 22 (by decide)).trans index
  have r24 : q 24 = T.slots := (kept 24 (by decide)).trans slots
  generalize value : readLE mem (sp + (136#64 + word (4 * k))) 4 = v at inside ⊢
  have back : word v.toNat = v := by simp [word]
  rv_window code ex
  simp only [r22, value, Core.CacheIndex.index (inside.trans small),
    Core.CacheIndex.wide (inside.trans small), Core.CacheIndex.times (inside.trans small), r24]
  refine ⟨load, _, .refl, _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, top,
    live_self (kept 3 (by decide)) (kept 4 (by decide)) r8 (kept 9 (by decide))
      (kept 20 (by decide))⟩, BitVec.add_comm .., r8, rfl⟩
  · exact (kept 18 (by decide)).trans fixed.1
  · exact (kept 21 (by decide)).trans fixed.2.1
  · exact (kept 27 (by decide)).trans fixed.2.2
  · exact r24
  · exact r22
  · exact back.symm
  · exact back.symm

/-- After a different entry the search goes to the next place or ends. -/
theorem scanMiss (h : At p sp T I cell guard base r (live r f T sp cell) 496#64 t) (lt : k < 8)
    (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (index : f 22 = sp + (136#64 + word (4 * k))) (other : t.regs 10 ≠ 0) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧ ∃ f, Fixed sp f ∧ f 24 = T.slots ∧
      (k + 1 < 8 ∧ f 22 = sp + (136#64 + word (4 * (k + 1))) ∧
        At p sp T I cell guard base r (live r f T sp cell) 464#64 u ∨
      At p sp T I cell guard base r (live r f T sp cell) 506#64 u)) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace other : q 10 ≠ 0 := other
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r22 : q 22 = sp + (136#64 + word (4 * k)) := (kept 22 (by decide)).trans index
  have next : sp + (136#64 + word (4 * k)) + 4 = sp + (136#64 + word (4 * (k + 1))) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·)
      ((by decide : ∀ k < 8, 136#64 + word (4 * k) + 4 = 136#64 + word (4 * (k + 1))) k lt)
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  rv_window code ex
  simp only [beq_iff_eq, other, ↓reduceIte]
  rv_window code ex
  simp only [r18, r22, next]
  refine ⟨_, .refl, rfl, Btcd.RiscV.put q 22 (sp + (136#64 + word (4 * (k + 1)))),
    ⟨r18, (kept 21 (by decide)).trans fixed.2.1, (kept 27 (by decide)).trans fixed.2.2⟩,
    (kept 24 (by decide)).trans slots, ?_⟩
  by_cases last : k + 1 < 8
  · refine .inl ⟨last, rfl, { keepH with
      pc := ?_, top := top, live := still _ rfl rfl rfl rfl rfl }⟩
    have ends : 168#64 ≠ 136#64 + word (4 * (k + 1)) :=
      (by decide : ∀ j < 8, 168#64 ≠ 136#64 + word (4 * j)) _ last
    refine ite_eq_left ?_
    rw [bne_iff_ne]
    exact fun eq => ends ((BitVec.add_right_inj _).mp eq)
  · refine .inr { keepH with pc := ?_, top := top, live := still _ rfl rfl rfl rfl rfl }
    obtain rfl : k = 7 := by omega
    refine ite_eq_right ?_
    rw [bne_iff_ne]
    exact fun ne => ne rfl

/-- For a known entry the code clears the mark and sets the age. -/
theorem known (srv : Serves lib p T I)
    (h : At p sp T I cell guard base r (live r f T sp cell) 1284#64 t) (held : Held T P sp t.mem)
    (lt : i < T.size) (one : f 23 = word i) (two : f 19 = word i)
    (next : ∀ u f, At p sp T I cell guard base r (live r f T sp cell) 1232#64 u →
      Held T P sp u.mem → Served p lib post u) : Served p lib post t := by
  have env := h.env (h.world.linked .insert)
  have small := h.world.layout.small
  have marks := h.world.fields.marksAt
  have load := h.world.load 240#64 8 (by decide) (by decide)
  have arrive : CheckedArrives p t (fun u =>
      Calling sp (live r f T sp cell) t.mem CacheTableCode.fetchAnd.base (here + 1320#64) u ∧
        u.regs 10 = T.marks + word (i / 8)) := by
    have point := h.point
    rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
    replace marks : readLE mem (T.place + 240#64) 8 = T.marks := marks
    have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
    have r23 : q 23 = word i := (kept 23 (by decide)).trans one
    have second : q 9 + 32 = T.place + 240#64 := by rw [r9, BitVec.add_assoc]; rfl
    rv_window code ex
    simp only [second, marks, r23, Core.CacheIndex.mark (lt.trans small)]
    exact ⟨load, _, .refl, ⟨rfl, rfl, rfl, top, by rv_saved kept⟩, rfl⟩
  obtain ⟨u, path, call, target⟩ := arrive
  refine .code path (h.world.marking srv (by decide) (by simp) call (by decide)
    (target ▸ CacheTable.mark_part h.world.layout lt) fun v site keep => ?_)
  have h2 := h.next (fun _ mem => mem) site keep (by decide) (by simp [CacheTable.moving])
  have held2 := held.after h.world keep (by decide) (by simp) (by decide) (by decide) (by decide)
  have env2 := h2.env (h2.world.linked .insert)
  have ages := h2.world.fields.epochsAt
  have load2 := h2.world.load 248#64 8 (by decide) (by decide)
  have age := h2.world.epoch lt
  have more : CheckedArrives p v (fun w => ∃ f,
      CallSite sp (live r f T sp cell) (here + 1232#64) w ∧
        Changes [(T.epochs + word (8 * (i / 64)), 8)] v.mem w.mem) := by
    have point := h2.point
    rv_tap_open point env2 v here coreRV64CuckooInsert as q mem top kept change code ex
    replace ages : readLE mem (T.place + 248#64) 8 = T.epochs := ages
    have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
    have r19 : q 19 = word i := (kept 19 (by decide)).trans two
    have first : q 9 + 40 = T.place + 248#64 := by rw [r9, BitVec.add_assoc]; rfl
    rv_window code ex
    simp only [first, ages, r19, Core.CacheIndex.signed (lt.trans small)]
    refine ⟨load2, age.1, age.2, ?_⟩
    generalize (readLE mem (T.epochs + word (8 * (i / 64))) 8 ||| _) = v
    have keep : Changes [(T.epochs + word (8 * (i / 64)), 8)] mem
      (storeLE 8 mem (T.epochs + word (8 * (i / 64))) v) := storeLE_changes
    change CheckedArrives p ⟨_, _, storeLE 8 mem (T.epochs + word (8 * (i / 64))) v⟩ _
    generalize storeLE 8 mem (T.epochs + word (8 * (i / 64))) v = heap at keep ⊢
    replace code := keep.mapped (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem; exact codeAway age.2.2 ex.2) code
    rv_window code ex
    exact ⟨_, .refl, _, ⟨rfl, top, live_self (kept 3 (by decide)) (kept 4 (by decide))
      (kept 8 (by decide)) r9 (kept 20 (by decide))⟩, keep⟩
  obtain ⟨w, path2, f, site2, keep2⟩ := more
  replace keep2 : Changes (spots sp [] ++ [T.epochRange]) v.mem w.mem := keep2.parts fun x mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨T.epochRange, by simp [spots], CacheTable.epoch_part h2.world.layout lt⟩
  exact .code path2 (next w f
    (h2.next (fun _ mem => mem) site2 keep2 (by decide) (by simp [CacheTable.moving]))
    (held2.after h2.world keep2 (by decide) (by simp) (by decide) (by decide) (by decide)))

/-- One comparison ends the search or goes to the next place. -/
theorem scanStep (srv : Serves lib p T I)
    (hit : ∀ u f, At p sp T I cell guard base r (live r f T sp cell) 1232#64 u →
      Held T P sp u.mem → Served p lib post u)
    (miss : ∀ u f, Fixed sp f → f 24 = T.slots →
      At p sp T I cell guard base r (live r f T sp cell) 506#64 u → Held T P sp u.mem →
      Served p lib post u)
    (h : At p sp T I cell guard base r (live r f T sp cell) 464#64 t) (lt : k < 8)
    (held : Held T P sp t.mem) (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (index : f 22 = sp + (136#64 + word (4 * k)))
    (again : ∀ u f, k + 1 < 8 → Fixed sp f → f 24 = T.slots →
      f 22 = sp + (136#64 + word (4 * (k + 1))) →
      At p sp T I cell guard base r (live r f T sp cell) 464#64 u → Held T P sp u.mem →
      Served p lib post u) : Served p lib post t := by
  obtain ⟨i, inside, u, path, g, fixed, slots, index, one, two, call, a0, a1, a2⟩ :=
    scanSite h lt held.locs fixed slots index
  have slot := h.world.slot inside
  have under : StackBlock.Within frame.zone [low] := by decide
  refine .code path (h.world.compare srv under call (by decide) a0 a1 a2 (by decide)
    ⟨slot.1, away slot.2.2 under⟩
    ⟨part h.world.read 320#64 32 (by decide), .atOffsets _ (by decide)⟩ fun v site keep _ => ?_)
  have h2 := h.next (qs := []) (fun _ mem => mem) site (by simpa using keep) (by decide) (by simp)
  have held2 := held.after (qs := []) h.world (by simpa using keep) (by decide) (by simp)
    (by decide) (by decide) (by decide)
  by_cases zero : v.regs 10 = 0
  · have more : CheckedArrives p v (fun w => w.mem = v.mem ∧
        At p sp T I cell guard base r (live r g T sp cell) 1284#64 w) := by
      have env := h2.env (h2.world.linked .insert)
      have point := h2.point
      have keepH := h2
      rv_tap_open point env v here coreRV64CuckooInsert as q mem top kept change code ex
      replace zero : q 10 = 0 := zero
      rv_window code ex
      simp only [zero, beq_self_eq_true, ↓reduceIte]
      exact ⟨_, .refl, rfl, { keepH with pc := rfl, top := top, live := by rv_saved kept }⟩
    obtain ⟨w, path, mem, go⟩ := more
    exact .code path (known srv go (mem ▸ held2) inside one two hit)
  · obtain ⟨w, path, mem, g, fixed, slots, ⟨more, index, go⟩ | go⟩ :=
      scanMiss h2 lt fixed slots index zero
    · exact .code path (again w g more fixed slots index go (mem ▸ held2))
    · exact .code path (miss w g fixed slots go (mem ▸ held2))

/-- The search ends. -/
theorem scanAll (srv : Serves lib p T I)
    (hit : ∀ u f, At p sp T I cell guard base r (live r f T sp cell) 1232#64 u →
      Held T P sp u.mem → Served p lib post u)
    (miss : ∀ u f, Fixed sp f → f 24 = T.slots →
      At p sp T I cell guard base r (live r f T sp cell) 506#64 u → Held T P sp u.mem →
      Served p lib post u) (n k : Nat) (size : k + (n + 1) = 8)
    (h : At p sp T I cell guard base r (live r f T sp cell) 464#64 t) (held : Held T P sp t.mem)
    (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (index : f 22 = sp + (136#64 + word (4 * k))) : Served p lib post t := by
  induction n generalizing k f t with
  | zero =>
    exact scanStep srv hit miss h (by omega) held fixed slots index fun _ _ more => by omega
  | succ n ih =>
    exact scanStep srv hit miss h (by omega) held fixed slots index
      fun u g _ fixed slots index go held => ih (k + 1) (by omega) go held fixed slots index

end BtcLean.Impl.ISA.RV64.CacheInsert
