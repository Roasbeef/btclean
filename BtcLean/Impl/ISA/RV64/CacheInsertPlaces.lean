import BtcLean.Impl.ISA.RV64.CacheInsertFill

/-!
  # The places of a new entry of Core's signature cache on RV64

  This is the block that computes the eight places of the entry.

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
/-- The first part of the block has two places and all pointers. -/
theorem placesStart (h : At p sp T I cell guard base r (live r f T sp cell) 52#64 t) :
    CheckedArrives p t (fun u => Changes (spots sp [(0#64, 168)]) t.mem u.mem ∧
      Filled T.size sp 2 6 u.mem ∧ u.regs 15 = word T.size ∧
      (∃ x : Word, x.toNat < 2 ^ 32 ∧ u.regs 14 = x * word T.size) ∧
      ∃ f, f 21 = sp + 136#64 ∧
        At p sp T I cell guard base r (live r f T sp cell) 256#64 u) := by
  have env := h.env (h.world.linked .insert)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64CuckooInsert as q mem top kept change code ex
  obtain ⟨e, at_⟩ : ∃ e, e = sp + 320#64 := ⟨_, rfl⟩
  have r8 : q 8 = e := (kept 8 (by decide)).trans at_.symm
  have r9 : q 9 = T.place + 208#64 := kept 9 (by decide)
  have first : DataAccess p.readable e 1 := by simpa using byte h.world at_ 0 (by decide)
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have done : Changes (spots sp [(0#64, 168)]) mem mem := .refl
  have part : Filled T.size sp 0 0 mem := ⟨.nil, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  rv_window code ex
  entry_loads
  iterate 4 skip_store
  entry_loads
  iterate 2 skip_store
  have sizeAt := (h.world.within done (by decide)).fields.sizeAt
  rw [near 232#64 24 rfl] at sizeAt
  have sizeLoad := near 232#64 24 rfl ▸ h.world.load 232#64 4 (by decide) (by decide)
  simp only [r8, r9, top, sizeAt]
  rv_loads [sizeLoad, byte h.world at_ _ (by decide), env.get (by decide)]
  iterate 4 skip_store
  entry_loads
  iterate 2 skip_store
  entry_loads
  place_store
  simp only [r8, top]
  refine holdTop env done (by decide) (by decide)
    (part.link (by decide) rfl (pointer at_ 0 (by decide))) ?_
  clear code done part
  intro _ done part
  have code : Mapped here coreRV64CuckooInsert _ := (Env.within env done (by decide)).text.1
  rv_window code ex
  link_store 1
  link_store 2
  entry_loads
  link_store 3
  place_store
  link_store 4
  simp only [r8, top]
  refine Env.hold env done (by decide) (by decide)
    (part.link (by decide) rfl (pointer at_ 5 (by decide))) fun heap done part => ?_
  refine ⟨_, .refl, done, part, rfl, ⟨_, read_four _ _, rfl⟩, _, ?_,
    keepH.write (fun _ mem => mem) ⟨rfl, top, live_self (kept 3 (by decide)) (kept 4 (by decide))
      (r8.trans at_) r9 (kept 20 (by decide))⟩ done (by decide)⟩
  rfl

end BtcLean.Impl.ISA.RV64.CacheInsert
