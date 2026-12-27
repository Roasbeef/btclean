import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # The choice of a place in Core's signature cache on RV64

  Without a free place the entry goes to the place after the last one that the
  code used. The code looks for this last place in the list of places.

  Checked claims:
  * The code chooses one of the eight places.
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

/-- The search for the last place looks at four places. -/
theorem pickRound {o : Word} (h : At p sp T I cell guard base r (live r f T sp cell) 588#64 t)
    (round : o = 136#64 ∨ o = 152#64) (index : t.regs 15 = sp + o) (fixed : Fixed sp f) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      ((∃ j < 8, u.regs 15 = word j ∧
        At p sp T I cell guard base r (live r f T sp cell) 604#64 u) ∨
      (o = 136#64 ∧ u.regs 15 = sp + 152#64 ∧
        At p sp T I cell guard base r (live r f T sp cell) 588#64 u))) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace index : q 15 = sp + o := index
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have least (x : Word) : ∃ j < 8, x &&& 7 = word j := by
    refine ⟨(x &&& 7).toNat, ?_, by simp [word]⟩
    have : (x &&& 7) < 8 := by bv_decide
    exact this
  have same (s : Nat → Word) (h3 : s 3 = q 3) (h4 : s 4 = q 4) (h8 : s 8 = q 8) (h9 : s 9 = q 9)
      (h18 : s 18 = q 18) (h19 : s 19 = q 19) (h20 : s 20 = q 20) (h21 : s 21 = q 21)
      (h22 : s 22 = q 22) (h23 : s 23 = q 23) (h24 : s 24 = q 24) (h25 : s 25 = q 25)
      (h26 : s 26 = q 26) (h27 : s 27 = q 27) : ∀ j ∈ saved, s j = live r f T sp cell j :=
    fun j mem => (saved_all (P := fun j => s j = q j).mpr
      ⟨h3, h4, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ j mem).trans (kept j mem)
  have found (s : Nat → Word) (value : ∃ j < 8, s 15 = word j) (t2 : s 2 = q 2)
      (live_ : ∀ j ∈ saved, s j = live r f T sp cell j) :
      CheckedArrives p ⟨here + 604#64, s, mem⟩ (fun u => u.mem = mem ∧
        ((∃ j < 8, u.regs 15 = word j ∧
          At p sp T I cell guard base r (live r f T sp cell) 604#64 u) ∨
        (o = 136#64 ∧ u.regs 15 = sp + 152#64 ∧
          At p sp T I cell guard base r (live r f T sp cell) 588#64 u))) := by
    obtain ⟨j, few, eq⟩ := value
    exact ⟨_, .refl, rfl, .inl ⟨j, few, eq,
      { keepH with pc := rfl, top := t2.trans top, live := live_ }⟩⟩
  have load (k : Word) (few : k = 136#64 ∨ k = 140#64 ∨ k = 144#64 ∨ k = 148#64 ∨ k = 152#64 ∨
      k = 156#64 ∨ k = 160#64 ∨ k = 164#64) : DataAccess p.readable (sp + k) 4 := by
    rcases few with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact env.get (by decide)
  have loads (k : Word) (few : k = 0 ∨ k = 4 ∨ k = 8 ∨ k = 12) :
      DataAccess p.readable (sp + o + k) 4 := by
    rw [BitVec.add_assoc]
    refine load _ ?_
    rcases round with rfl | rfl <;> rcases few with rfl | rfl | rfl | rfl <;> decide
  have head : DataAccess p.readable (sp + o) 4 := by simpa using loads 0 (.inl rfl)
  rv_window code ex
  simp only [index]
  refine ⟨head, ?_⟩
  split
  · rv_block code 604 588
    rw [index]
    refine ⟨loads _ (by decide), ?_⟩
    split
    · rv_block code 604 588
      rv_block code 604 588
      refine found _ (least _) ?_ (same _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl
    · rv_block code 604 588
      rw [index]
      refine ⟨loads _ (by decide), ?_⟩
      split
      · rv_block code 604 588
        refine found _ (least _) ?_ (same _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl
      · rv_block code 604 588
        rw [index]
        refine ⟨loads _ (by decide), ?_⟩
        split
        · rv_block code 604 588
          refine found _ (least _) ?_ (same _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl
        · rv_block code 604 588
          have next : sp + o + 16 = sp + (o + 16) := BitVec.add_assoc ..
          rw [index, r18, next]
          rcases round with eq | eq
          · have far : sp + (o + 16) = sp + 152#64 := by rw [eq]; rfl
            rw [far, ite_eq_right (by
              rw [beq_iff_eq]
              exact fun eq => absurd ((BitVec.add_right_inj _).mp eq) (by decide))]
            refine ⟨_, .refl, rfl, .inr ⟨eq, rfl, { keepH with
              pc := rfl
              top := top
              live := same _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ }⟩⟩ <;> rfl
          · have far : sp + (o + 16) = sp + 168#64 := by rw [eq]; rfl
            rw [far, ite_eq_left (by rw [beq_iff_eq])]
            rv_block code 604 588
            refine found _ ⟨1, by decide, ?_⟩ ?_
              (same _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl
  · rv_block code 604 588
    refine found _ (least _) ?_ (same _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl

/-- The code chooses one of the places of the entry. -/
theorem pick (h : At p sp T I cell guard base r (live r f T sp cell) 560#64 t)
    (fixed : Fixed sp f) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧ ∃ j < 8, u.regs 15 = word j ∧
      At p sp T I cell guard base r (live r f T sp cell) 604#64 u) := by
  have more : CheckedArrives p t (fun u => u.mem = t.mem ∧ u.regs 15 = sp + 136#64 ∧
      At p sp T I cell guard base r (live r f T sp cell) 588#64 u) := by
    have env := h.env (h.world.linked .insert)
    have point := h.point
    have keepH := h
    rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
    have r21 := (kept 21 (by decide)).trans fixed.2.1
    rv_block code 588
    exact ⟨_, .refl, rfl, r21, { keepH with
      pc := rfl, top := top, live := by rv_saved kept }⟩
  obtain ⟨u, path, mem, index, go⟩ := more
  obtain ⟨v, path2, mem2, found | ⟨-, index, go⟩⟩ := pickRound go (.inl rfl) index fixed
  · exact ⟨v, path.trans path2, mem2.trans mem, found⟩
  obtain ⟨w, path3, mem3, found | ⟨no, -⟩⟩ := pickRound go (.inr rfl) index fixed
  · exact ⟨w, (path.trans path2).trans path3, (mem3.trans mem2).trans mem, found⟩
  · exact absurd no (by decide)

/-- The code passes the chosen entry of the table to memcpy. -/
theorem moveSite {j : Nat} (h : At p sp T I cell guard base r (live r f T sp cell) 604#64 t)
    (few : j < 8) (index : t.regs 15 = word j) (locs : Locs T.size (sp + 136#64) 8 t.mem)
    (fixed : Fixed sp f) (slots : f 24 = T.slots) :
    ∃ i < T.size, CheckedArrives p t (fun u => ∃ f, Fixed sp f ∧ f 24 = T.slot i ∧
      f 19 = word i ∧ f 23 = word i ∧
      Calling sp (live r f T sp cell) t.mem Service.copy.base (here + 648#64) u ∧
      u.regs 10 = sp + 168#64 ∧ u.regs 11 = T.slot i ∧ u.regs 12 = word 32) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have small := h.world.layout.small
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace index : q 15 = word j := index
  have inside := locs j few
  rw [BitVec.add_assoc] at inside
  replace inside : (readLE mem (sp + (136#64 + word (4 * j))) 4).toNat < T.size := inside
  have load := env.get ((by decide : ∀ k < 8, Slot routine (136#64 + word (4 * k)) 4) j few)
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r21 := (kept 21 (by decide)).trans fixed.2.1
  have r24 : q 24 = T.slots := (kept 24 (by decide)).trans slots
  have r27 := (kept 27 (by decide)).trans fixed.2.2
  refine ⟨_, inside, ?_⟩
  generalize value : readLE mem (sp + (136#64 + word (4 * j))) 4 = v at inside ⊢
  have back : word v.toNat = v := by simp [word]
  rv_window code ex
  have shape : word j <<< 2 + (144 + (sp + (64 + -72))) = sp + (136#64 + word (4 * j)) := by
    rw [show word j <<< 2 = word (4 * j) from
      (by decide : ∀ j < 8, word j <<< 2 = word (4 * j)) j few]
    generalize word (4 * j) = x
    bv_decide
  simp only [index, top, shape, value, Core.CacheIndex.index (inside.trans small),
    Core.CacheIndex.wide (inside.trans small), Core.CacheIndex.times (inside.trans small), r24]
  exact ⟨load, arriveSelf ⟨⟨r18, r21, r27⟩, rfl, back.symm, back.symm, ⟨rfl, rfl, rfl, top,
    live_self (kept 3 (by decide)) (kept 4 (by decide)) (kept 8 (by decide)) (kept 9 (by decide))
      (kept 20 (by decide))⟩, r18, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
