import BtcLean.Impl.ISA.RV64.CacheInsertFill
import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # The ages after a move in Core's signature cache on RV64

  After a move the code swaps the ages of the two entries. Then it starts to
  read the words of the new current entry.

  Checked claims:
  * The code changes only the ages and temporary parts of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs read_four scaled)
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r f : Nat → Word} {t : State} {i : Nat}

/-- The code computes the new word of ages and saves the old age. -/
theorem swapAge (h : At p sp T I cell guard base r (live r f T sp cell) 680#64 t)
    (lt : i < T.size) (index : f 23 = word i) (fixed : Fixed sp f) :
    CheckedArrives p t (fun u => ∃ f, Fixed sp f ∧
      Changes (spots sp [(56#64, 8)]) t.mem u.mem ∧
      u.regs 11 = T.epochs + word (8 * (i / 64)) ∧
      At p sp T I cell guard base r (live r f T sp cell) 724#64 u) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  have small := h.world.layout.small
  have ages := h.world.fields.epochsAt
  have load := h.world.load 248#64 8 (by decide) (by decide)
  have age := h.world.epoch lt
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace ages : readLE mem (T.place + 248#64) 8 = T.epochs := ages
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r23 : q 23 = word i := (kept 23 (by decide)).trans index
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r21 := (kept 21 (by decide)).trans fixed.2.1
  have r27 := (kept 27 (by decide)).trans fixed.2.2
  have first : q 9 + 40 = T.place + 248#64 := by rw [r9, BitVec.add_assoc]; rfl
  have done : Changes (spots sp [(56#64, 8)]) mem mem := .refl
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  rv_window code ex
  simp only [first, ages, r23, Core.CacheIndex.signed (lt.trans small)]
  refine ⟨load, age.1, ?_⟩
  rv_toss env done code ex here coreRV64CuckooInsert with [top]
  split
  · exact arriveSelf ⟨⟨r18, r21, r27⟩, done, rfl, keepH.write (fun _ mem => mem)
      ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ done (by decide)⟩
  · rv_block code 724
    exact arriveSelf ⟨⟨r18, r21, r27⟩, done, rfl, keepH.write (fun _ mem => mem)
      ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ done (by decide)⟩

set_option maxHeartbeats 1000000 in
-- The block has many stores to the frame.
/-- The code reads the first three words of the new current entry and stores
the ages. -/
theorem firstWords (h : At p sp T I cell guard base r (live r f T sp cell) 724#64 t)
    (lt : i < T.size) (fixed : Fixed sp f) (target : t.regs 11 = T.epochs + word (8 * (i / 64)))
    (links : ∀ k < 6, readLE t.mem (sp + word (8 * k)) 8 = sp + (328#64 + word (4 * k))) :
    CheckedArrives p t (fun u => ∃ f, Fixed sp f ∧
      Changes (spots sp [(104#64, 32)] ++ [T.epochRange]) t.mem u.mem ∧
      u.regs 13 = word T.size ∧ (u.regs 14).toNat < 2 ^ 32 ∧ (u.regs 12).toNat < 2 ^ 32 ∧
      (u.regs 15).toNat < 2 ^ 32 ∧ u.regs 16 = sp + 332#64 ∧
      At p sp T I cell guard base r (live r f T sp cell) 854#64 u) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  have age := h.world.epoch lt
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace target : q 11 = T.epochs + word (8 * (i / 64)) := target
  obtain ⟨e, at_⟩ : ∃ e, e = sp + 320#64 := ⟨_, rfl⟩
  have r8 : q 8 = e := (kept 8 (by decide)).trans at_.symm
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r21 := (kept 21 (by decide)).trans fixed.2.1
  have r27 := (kept 27 (by decide)).trans fixed.2.2
  have fourth : q 27 = e + 4#64 := by rw [r27, at_, BitVec.add_assoc]; rfl
  have done : Changes (spots sp [(104#64, 32)]) mem mem := .refl
  have link (k : Nat) (few : k < 6) :
      readLE mem (sp + word (8 * k)) 8 = e + BitVec.ofNat 64 (8 + 4 * k) :=
    (links k few).trans (pointer at_ k few).symm
  have link0 : readLE mem sp 8 = e + 8#64 := by simpa [word] using link 0 (by decide)
  have link1 : readLE mem (sp + 8#64) 8 = e + 12#64 := link 1 (by decide)
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  rv_window code ex
  have small := h.world.layout.small
  have first : DataAccess p.readable e 1 := by simpa using byte h.world at_ 0 (by decide)
  have front : DataAccess p.readable sp 8 := by simpa using env.get (o := 0#64) (n := 8) (by decide)
  simp only [top, link0, fourth, r8, BitVec.add_assoc, BitVec.reduceAdd]
  rv_loads [front, first, byte h.world at_ _ (by decide)]
  rv_toss env done code ex here coreRV64CuckooInsert with [top]
  have link1 : readLE _ (sp + 8) 8 = e + 12#64 :=
    (done.read (StackBlock.clearSpot sp 8#64 8 (by decide))).trans link1
  simp only [top]
  rv_loads [env.get (by decide)]
  iterate 11 rv_toss env done code ex here coreRV64CuckooInsert with [top]
  have sizeAt := (h.world.within done (by decide)).fields.sizeAt
  have sizeLoad := h.world.load 232#64 4 (by decide) (by decide)
  simp only [top, r9, link1, target, BitVec.add_assoc, BitVec.reduceAdd]
  rv_loads [sizeLoad, byte h.world at_ _ (by decide), env.get (by decide)]
  refine storeAway age.2 code ex fun heap keep code => ?_
  have wide : Changes (spots sp [(104#64, 32)] ++ [T.epochRange]) mem heap :=
    (done.mono fun _ mem => List.mem_append_left _ mem).trans (keep.parts fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨T.epochRange, by simp, CacheTable.epoch_part h.world.layout lt⟩)
  exact arriveSelf ⟨⟨r18, r21, r27⟩, wide, sizeAt, read_four _ _, read_four _ _, read_four _ _,
    by rw [show sp + 332#64 = e + 12#64 by rw [at_, BitVec.add_assoc]; rfl]; rfl,
    keepH.next (fun _ mem => mem) ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ wide (by decide)
      (by simp [CacheTable.moving])⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
