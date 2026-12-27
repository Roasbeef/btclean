import BtcLean.Impl.ISA.RV64.CacheInsertCounted
import BtcLean.Impl.ISA.RV64.CacheInsertFill
import BtcLean.Impl.ISA.RV64.CacheInsertScan

/-!
  # The code for the places after a move in Core's signature cache on RV64

  After a move the code computes the eight places of the new current entry and
  counts the move.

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
/-- The code computes the first two places of the new current entry. -/
theorem rehashStart (h : At p sp T I cell guard base r (live r f T sp cell) 854#64 t)
    (fixed : Fixed sp f) (size : t.regs 13 = word T.size) (short0 : (t.regs 14).toNat < 2 ^ 32)
    (short1 : (t.regs 12).toNat < 2 ^ 32) (short2 : (t.regs 15).toNat < 2 ^ 32)
    (second : t.regs 16 = sp + 332#64) (turn : readLE t.mem (sp + 48#64) 8 = c)
    (links : ∀ k < 6, readLE t.mem (sp + word (8 * k)) 8 = sp + (328#64 + word (4 * k))) :
    CheckedArrives p t (fun u => ∃ f, Fixed sp f ∧
      Changes (spots sp [(48#64, 120)]) t.mem u.mem ∧ Counted T.size sp 2 c u.mem ∧
      u.regs 13 = word T.size ∧ (∃ x : Word, x.toNat < 2 ^ 32 ∧ u.regs 15 = x * word T.size) ∧
      (u.regs 29).toNat < 2 ^ 32 ∧ (u.regs 10).toNat < 2 ^ 32 ∧ (u.regs 28).toNat < 2 ^ 32 ∧
      u.regs 16 = sp + 348#64 ∧ u.regs 6 = 0xffffffff#64 ∧
      At p sp T I cell guard base r (live r f T sp cell) 1026#64 u) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace size : q 13 = word T.size := size
  replace short0 : (q 14).toNat < 2 ^ 32 := short0
  replace short1 : (q 12).toNat < 2 ^ 32 := short1
  replace short2 : (q 15).toNat < 2 ^ 32 := short2
  replace turn : readLE mem (sp + 48#64) 8 = c := turn
  obtain ⟨e, at_⟩ : ∃ e, e = sp + 320#64 := ⟨_, rfl⟩
  replace second : q 16 = e + 12#64 := by
    rw [at_, BitVec.add_assoc]; exact second
  have r8 : q 8 = e := (kept 8 (by decide)).trans at_.symm
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r18 : q 18 = sp + 168#64 := (kept 18 (by decide)).trans fixed.1
  have r21 := (kept 21 (by decide)).trans fixed.2.1
  have r27 := (kept 27 (by decide)).trans fixed.2.2
  have done : Changes (spots sp [(48#64, 120)]) mem mem := .refl
  have link (k : Nat) (few : k < 6) :
      readLE mem (sp + word (8 * k)) 8 = e + BitVec.ofNat 64 (8 + 4 * k) :=
    (links k few).trans (pointer at_ k few).symm
  have still (s : Nat → Word) (e8 : s 8 = q 8) (e3 : s 3 = q 3) (e4 : s 4 = q 4) (e9 : s 9 = q 9)
      (e20 : s 20 = q 20) : ∀ j ∈ saved, s j = live r s T sp cell j :=
    live_self (e3.trans (kept 3 (by decide))) (e4.trans (kept 4 (by decide)))
      (e8.trans (kept 8 (by decide))) (e9.trans (kept 9 (by decide)))
      (e20.trans (kept 20 (by decide)))
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have first : DataAccess p.readable e 1 := by simpa using byte h.world at_ 0 (by decide)
  have part : Counted T.size sp 0 c mem := ⟨.nil, turn⟩
  have link2 : readLE mem (sp + 16) 8 = e + 16#64 := link 2 (by decide)
  have link3 : readLE mem (sp + 24) 8 = e + 20#64 := link 3 (by decide)
  rv_window code ex
  simp only [top, size, second, link2, link3, BitVec.add_assoc, BitVec.reduceAdd]
  have loadAt (k : Nat) (lt : k < 32) := byte h.world at_ k lt
  rv_loads [loadAt _ (by decide), env.get (by decide)]
  iterate 2 byte_store
  have link4 : readLE _ (sp + 32) 8 = e + 24#64 :=
    (done.read (StackBlock.clearSpot sp 32#64 8 (by decide))).trans (link 4 (by decide))
  simp only [top, link4]
  rv_loads [loadAt _ (by decide), env.get (by decide)]
  byte_store
  rv_loads [loadAt _ (by decide)]
  iterate 11 byte_store
  rv_loads [loadAt _ (by decide)]
  byte_store
  have link5 : readLE _ (sp + 40) 8 = e + 28#64 :=
    (done.read (StackBlock.clearSpot sp 40#64 8 (by decide))).trans (link 5 (by decide))
  simp only [top, link5, BitVec.add_assoc, BitVec.reduceAdd]
  rv_loads [loadAt _ (by decide), env.get (by decide)]
  byte_store
  simp only [top]
  rv_loads [loadAt _ (by decide), env.get (by decide)]
  have mask : (-1 : Word) >>> 32 = 0xffffffff#64 := by decide
  simp only [size, mask]
  refine Env.hold env done (by decide) (by decide)
    (part.pair (by decide) rfl short0 short1 small pos) fun heap done part => ?_
  exact arriveSelf ⟨⟨r18, r21, r27⟩, done, part, size, ⟨_, short2, rfl⟩, read_four _ _,
    read_four _ _, read_four _ _,
    by rw [show sp + 348#64 = e + 28#64 by rw [at_, BitVec.add_assoc]; rfl]; rfl, rfl,
    keepH.write (fun _ mem => mem) ⟨rfl, top, still _ rfl rfl rfl rfl rfl⟩ done (by decide)⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
