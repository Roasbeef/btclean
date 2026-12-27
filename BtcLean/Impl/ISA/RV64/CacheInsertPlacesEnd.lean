import BtcLean.Impl.ISA.RV64.CacheInsertPlaces

/-!
  # All places of a new entry of Core's signature cache on RV64

  This is the second part of the block that computes the eight places of the
  entry.

  Checked claims:
  * All places are indices of the table.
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
  {base : Memory} {r f : Nat → Word} {t : State}

set_option maxHeartbeats 1000000 in
-- The block has many stores to the frame.
/-- The second part of the block computes the other places. -/
theorem placesEnd (h : At p sp T I cell guard base r (live r f T sp cell) 256#64 t)
    (part : Filled T.size sp 2 6 t.mem) (size : t.regs 15 = word T.size)
    (fourth : ∃ x : Word, x.toNat < 2 ^ 32 ∧ t.regs 14 = x * word T.size)
    (array : f 21 = sp + 136#64) :
    CheckedArrives p t (fun u => Changes (spots sp [(0#64, 168)]) t.mem u.mem ∧
      Filled T.size sp 8 6 u.mem ∧ ∃ f, f 18 = sp + 168#64 ∧ f 21 = sp + 136#64 ∧
      f 22 = sp + 136#64 ∧ f 24 = T.slots ∧ f 27 = sp + 324#64 ∧
      At p sp T I cell guard base r (live r f T sp cell) 464#64 u) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  obtain ⟨x, short, fourth⟩ := fourth
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  replace size : q 15 = word T.size := size
  replace fourth : q 14 = x * word T.size := fourth
  replace part : Filled T.size sp 2 6 mem := part
  obtain ⟨e, at_⟩ : ∃ e, e = sp + 320#64 := ⟨_, rfl⟩
  have r8 : q 8 = e := (kept 8 (by decide)).trans at_.symm
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have r21 : q 21 = sp + 136#64 := (kept 21 (by decide)).trans array
  have first : DataAccess p.readable e 1 := by simpa using byte h.world at_ 0 (by decide)
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have done : Changes (spots sp [(0#64, 168)]) mem mem := .refl
  rv_window code ex
  entry_loads
  iterate 8 skip_store
  entry_loads
  iterate 2 skip_store
  entry_loads
  iterate 2 skip_store
  simp only [top, fourth]
  rv_hold env done code ex here coreRV64CuckooInsert part with [r8, r9, top] :=
    part.push (by decide) rfl (scaled small pos short) small
  entry_loads
  simp only [size]
  place_store
  entry_loads
  iterate 6 skip_store
  simp only [size]
  place_store
  entry_loads
  skip_store
  have slotsAt := (h.world.within done (by decide)).fields.slotsAt
  simp only [r9, slotsAt]
  refine ⟨h.world.load 208#64 8 (by decide) (by decide), ?_⟩
  skip_store
  entry_loads
  place_store
  entry_loads
  simp only [size]
  place_store
  simp only [top]
  refine Env.hold env done (by decide) (by decide)
    (part.push (by decide) rfl (scaled small pos (read_four _ _)) small) fun heap done part => ?_
  refine ⟨_, .refl, done, part, _, ?_, ?_, ?_, ?_, ?_,
    keepH.write (fun _ mem => mem) ⟨rfl, top, live_self (kept 3 (by decide)) (kept 4 (by decide))
      (r8.trans at_) r9 (kept 20 (by decide))⟩ done (by decide)⟩
  · rfl
  · exact r21
  · exact r21
  · rfl
  · change e + 4 = _
    rw [at_, BitVec.add_assoc]
    rfl

/-- The code computes the eight places and the pointers. -/
theorem places (h : At p sp T I cell guard base r (live r f T sp cell) 52#64 t) :
    CheckedArrives p t (fun u => Changes (spots sp [(0#64, 168)]) t.mem u.mem ∧
      Filled T.size sp 8 6 u.mem ∧ ∃ f, f 18 = sp + 168#64 ∧ f 21 = sp + 136#64 ∧
      f 22 = sp + 136#64 ∧ f 24 = T.slots ∧ f 27 = sp + 324#64 ∧
      At p sp T I cell guard base r (live r f T sp cell) 464#64 u) := by
  obtain ⟨u, path, keep, part, size, fourth, f, array, h⟩ := placesStart h
  obtain ⟨v, path2, keep2, done⟩ := placesEnd h part size fourth array
  exact ⟨v, path.trans path2, keep.trans keep2, done⟩

end BtcLean.Impl.ISA.RV64.CacheInsert
