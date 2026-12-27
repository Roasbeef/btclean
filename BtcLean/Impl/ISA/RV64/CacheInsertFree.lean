import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # The search for a free place in Core's signature cache on RV64

  The code looks for a marked place among the eight places of the entry.

  Checked claims:
  * The search changes nothing and ends at one of two places in the code.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open CoreSha (Service)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open Eval.WitnessHash (codeAway saved_all)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r f : Nat → Word} {t : State} {lib : Library} {post : State → Prop}
  {P : List UInt8 → Prop} {k i : Nat}

/-- The code looks at the mark of one place. -/
theorem freeStep (h : At p sp T I cell guard base r (live r f T sp cell) 524#64 t) (lt : k < 8)
    (locs : Locs T.size (sp + 136#64) 8 t.mem) (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (marks : t.regs 13 = T.marks) (index : t.regs 14 = sp + (136#64 + word (4 * k))) :
    CheckedArrives p t (fun u => ∃ f, u.mem = t.mem ∧ Fixed sp f ∧ f 24 = T.slots ∧
      ((∃ i < T.size, f 23 = word i ∧ f 25 = word (i / 8) ∧
        At p sp T I cell guard base r (live r f T sp cell) 1150#64 u) ∨
      (k + 1 < 8 ∧ u.regs 13 = T.marks ∧ u.regs 14 = sp + (136#64 + word (4 * (k + 1))) ∧
        At p sp T I cell guard base r (live r f T sp cell) 524#64 u) ∨
      At p sp T I cell guard base r (live r f T sp cell) 560#64 u)) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  have small := h.world.layout.small
  have inside := locs k lt
  rw [BitVec.add_assoc] at inside
  have mark := (h.world.mark inside).1
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace marks : q 13 = T.marks := marks
  replace index : q 14 = sp + (136#64 + word (4 * k)) := index
  replace inside : (readLE mem (sp + (136#64 + word (4 * k))) 4).toNat < T.size := inside
  have load := env.get ((by decide : ∀ k < 8, Slot routine (136#64 + word (4 * k)) 4) k lt)
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r21 := (kept 21 (by decide)).trans fixed.2.1
  have r24 : q 24 = T.slots := (kept 24 (by decide)).trans slots
  have r27 := (kept 27 (by decide)).trans fixed.2.2
  have next : sp + (136#64 + word (4 * k)) + 4 = sp + (136#64 + word (4 * (k + 1))) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·)
      ((by decide : ∀ k < 8, 136#64 + word (4 * k) + 4 = 136#64 + word (4 * (k + 1))) k lt)
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  replace mark : DataAccess p.readable
    (T.marks + word ((readLE mem (sp + (136#64 + word (4 * k))) 4).toNat / 8)) 1 := mark
  generalize value : readLE mem (sp + (136#64 + word (4 * k))) 4 = v at inside mark ⊢
  have back : word v.toNat = v := by simp [word]
  have offset := Core.CacheIndex.mark (inside.trans small)
  rw [back] at offset
  rv_window code ex
  simp only [index, value, Core.CacheIndex.index (inside.trans small), marks, offset]
  refine ⟨load, mark, ?_⟩
  split
  · exact arriveSelf ⟨rfl, ⟨r18, r21, r27⟩, r24, .inl ⟨v.toNat, inside, back.symm, rfl,
      { keepH with pc := rfl, top := top, live := still _ rfl rfl rfl rfl rfl }⟩⟩
  · rv_window code ex
    simp only [index, r18, next]
    by_cases last : k + 1 < 8
    · have ends : 168#64 ≠ 136#64 + word (4 * (k + 1)) :=
        (by decide : ∀ j < 8, 168#64 ≠ 136#64 + word (4 * j)) _ last
      rw [ite_eq_left (by rw [bne_iff_ne]; exact fun eq => ends ((BitVec.add_right_inj _).mp eq))]
      exact arriveSelf ⟨rfl, ⟨r18, r21, r27⟩, r24, .inr (.inl ⟨last, marks, rfl,
        { keepH with pc := rfl, top := top, live := still _ rfl rfl rfl rfl rfl }⟩)⟩
    · obtain rfl : k = 7 := by omega
      rw [ite_eq_right (by rw [bne_iff_ne]; exact fun ne => ne rfl)]
      exact arriveSelf ⟨rfl, ⟨r18, r21, r27⟩, r24, .inr (.inr
        { keepH with pc := rfl, top := top, live := still _ rfl rfl rfl rfl rfl })⟩

/-- The search ends. -/
theorem freeAll (n k : Nat) (size : k + (n + 1) = 8)
    (h : At p sp T I cell guard base r (live r f T sp cell) 524#64 t)
    (locs : Locs T.size (sp + 136#64) 8 t.mem) (fixed : Fixed sp f) (slots : f 24 = T.slots)
    (marks : t.regs 13 = T.marks) (index : t.regs 14 = sp + (136#64 + word (4 * k))) :
    CheckedArrives p t (fun u => ∃ f, u.mem = t.mem ∧ Fixed sp f ∧ f 24 = T.slots ∧
      ((∃ i < T.size, f 23 = word i ∧ f 25 = word (i / 8) ∧
        At p sp T I cell guard base r (live r f T sp cell) 1150#64 u) ∨
      At p sp T I cell guard base r (live r f T sp cell) 560#64 u)) := by
  induction n generalizing k f t with
  | zero =>
    obtain ⟨u, path, g, mem, fixed, slots, found | ⟨more, -⟩ | done⟩ :=
      freeStep h (by omega) locs fixed slots marks index
    · exact ⟨u, path, g, mem, fixed, slots, .inl found⟩
    · omega
    · exact ⟨u, path, g, mem, fixed, slots, .inr done⟩
  | succ n ih =>
    obtain ⟨u, path, g, mem, fixed, slots, found | ⟨-, marks, index, go⟩ | done⟩ :=
      freeStep h (by omega) locs fixed slots marks index
    · exact ⟨u, path, g, mem, fixed, slots, .inl found⟩
    · obtain ⟨v, path2, rest⟩ := ih (k + 1) (by omega) go (mem ▸ locs) fixed slots marks index
      exact ⟨v, path.trans path2, mem ▸ rest⟩
    · exact ⟨u, path, g, mem, fixed, slots, .inr done⟩

/-- The loop starts. -/
theorem freeStart (h : At p sp T I cell guard base r (live r f T sp cell) 520#64 t)
    (locs : Locs T.size (sp + 136#64) 8 t.mem) (fixed : Fixed sp f) (slots : f 24 = T.slots) :
    CheckedArrives p t (fun u => ∃ f, u.mem = t.mem ∧ Fixed sp f ∧ f 24 = T.slots ∧
      ((∃ i < T.size, f 23 = word i ∧ f 25 = word (i / 8) ∧
        At p sp T I cell guard base r (live r f T sp cell) 1150#64 u) ∨
      At p sp T I cell guard base r (live r f T sp cell) 560#64 u)) := by
  have env := h.env (h.world.linked .insert)
  have marks := h.world.fields.marksAt
  have load := h.world.load 240#64 8 (by decide) (by decide)
  have more : CheckedArrives p t (fun u => u.mem = t.mem ∧ u.regs 13 = T.marks ∧
      u.regs 14 = sp + (136#64 + word (4 * 0)) ∧
      At p sp T I cell guard base r (live r f T sp cell) 524#64 u) := by
    have point := h.point
    have keepH := h
    rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
    replace marks : readLE mem (T.place + 240#64) 8 = T.marks := marks
    have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
    have r21 := (kept 21 (by decide)).trans fixed.2.1
    have second : q 9 + 32 = T.place + 240#64 := by rw [r9, BitVec.add_assoc]; rfl
    rv_block code 524
    rw [second]
    exact ⟨load, _, .refl, rfl, marks, r21, { keepH with
      pc := rfl, top := top, live := by rv_saved kept }⟩
  obtain ⟨u, path, mem, marks, index, go⟩ := more
  obtain ⟨v, path2, rest⟩ := freeAll 7 0 (by decide) go (mem ▸ locs) fixed slots marks index
  exact ⟨v, path.trans path2, mem ▸ rest⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
