import BtcLean.Impl.ISA.RV64.CacheInsertRehash
import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # All places after a move in Core's signature cache on RV64

  This is the second part of the block that computes the places of the new
  current entry and counts the move.

  Checked claims:
  * All places are indices of the table.
  * The counter goes up by one.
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
  {base : Memory} {r f : Nat → Word} {t : State} {c : Word}

-- The next tactic names the facts of the theorem below.
set_option hygiene false in
/-- Follow a store to a part of the frame without places. -/
local macro "byte_store" : tactic =>
  `(tactic| rv_hold env done code ex here coreRV64CuckooInsert part with [top] :=
      part.skip (by decide) (by decide))

set_option maxHeartbeats 2000000 in
-- The block has many stores to the frame.
/-- The code computes the other places and counts the move. -/
theorem rehashEnd (h : At p sp T I cell guard base r (live r f T sp cell) 1026#64 t)
    (fixed : Fixed sp f) (part : Counted T.size sp 2 c t.mem) (size : t.regs 13 = word T.size)
    (third : ∃ x : Word, x.toNat < 2 ^ 32 ∧ t.regs 15 = x * word T.size)
    (short3 : (t.regs 29).toNat < 2 ^ 32) (short4 : (t.regs 10).toNat < 2 ^ 32)
    (short5 : (t.regs 28).toNat < 2 ^ 32) (last : t.regs 16 = sp + 348#64)
    (mask : t.regs 6 = 0xffffffff#64) :
    CheckedArrives p t (fun u => ∃ f, Fixed sp f ∧
      Changes (spots sp [(48#64, 120)]) t.mem u.mem ∧ Locs T.size (sp + 136#64) 8 u.mem ∧
      readLE u.mem (sp + 48#64) 8 = ((c + 1).truncate 32).signExtend 64 &&& 255 ∧
      u.regs 16 = T.depth ∧ u.regs 30 = ((c + 1).truncate 32).signExtend 64 &&& 255 ∧
      At p sp T I cell guard base r (live r f T sp cell) 1138#64 u) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  obtain ⟨x, short2, third⟩ := third
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace size : q 13 = word T.size := size
  replace third : q 15 = x * word T.size := third
  replace short3 : (q 29).toNat < 2 ^ 32 := short3
  replace short4 : (q 10).toNat < 2 ^ 32 := short4
  replace short5 : (q 28).toNat < 2 ^ 32 := short5
  replace mask : q 6 = 0xffffffff#64 := mask
  replace part : Counted T.size sp 2 c mem := part
  obtain ⟨e, at_⟩ : ∃ e, e = sp + 320#64 := ⟨_, rfl⟩
  replace last : q 16 = e + 28#64 := by
    rw [at_, BitVec.add_assoc]; exact last
  have r8 : q 8 = e := (kept 8 (by decide)).trans at_.symm
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r21 := (kept 21 (by decide)).trans fixed.2.1
  have r27 := (kept 27 (by decide)).trans fixed.2.2
  have done : Changes (spots sp [(48#64, 120)]) mem mem := .refl
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have loadAt (k : Nat) (lt : k < 32) := byte h.world at_ k lt
  rv_window code ex
  simp only [top, last, BitVec.add_assoc, BitVec.reduceAdd]
  rv_loads [loadAt _ (by decide), env.get (by decide)]
  iterate 4 byte_store
  have turn : readLE _ (sp + 48) 8 = c := part.2
  have depthAt := (h.world.within done (by decide)).fields.depthAt
  have depthLoad := h.world.load 296#64 1 (by decide) (by decide)
  simp only [top, r9, turn, size, mask, BitVec.add_assoc, BitVec.reduceAdd, depthAt]
  rv_loads [depthLoad, env.get (by decide)]
  simp only [third]
  rv_hold env done code ex here coreRV64CuckooInsert part with [top] :=
    part.pair (by decide) rfl short2 short3 small pos
  rv_hold env done code ex here coreRV64CuckooInsert part with [top] := part.count (by decide)
  simp only [size, mask]
  rv_hold env done code ex here coreRV64CuckooInsert part with [top] :=
    part.pair (by decide) rfl short4 short5 small pos
  simp only [top, size, mask]
  refine Env.hold env done (by decide) (by decide)
    (part.pair (by decide) rfl (read_four _ _) (read_four _ _) small pos) fun heap done part => ?_
  exact arriveSelf ⟨⟨r18, r21, r27⟩, done, part.1, part.2, rfl, rfl,
    keepH.write (fun _ mem => mem) ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ done (by decide)⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
