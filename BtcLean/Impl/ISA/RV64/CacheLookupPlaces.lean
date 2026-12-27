import BtcLean.Impl.ISA.Core.CacheLocs
import BtcLean.Impl.ISA.RV64.CacheLookupEnter
import BtcLean.Impl.ISA.RV64.FrameWrites

/-!
  # The eight places of a lookup in Core's signature cache on RV64

  SignatureCache::Get copies the entry to its frame and multiplies each 32-bit
  word of the copy by the number of entries.

  Checked claim:
  * The array of the eight places holds indices of the table.
-/

namespace BtcLean.Impl.ISA.RV64.CacheLookup

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CacheTables
open Core (CacheImports CacheTable Locs scaled read_four)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (saved_all aligned_add)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r : Nat → Word} {t : State}

/-- The live registers in front of the comparisons. S8 is the array of entries,
S9 the end of the array of places. -/
def ready (g : Nat → Word) (T : CacheTable) (I : CacheImports) (sp cell : Word) : Nat → Word :=
  fun j => if j = 9 then sp + 40#64 else if j = 24 then T.slots else if j = 25 then sp + 72#64
    else live g T I cell j

set_option maxHeartbeats 1000000 in
-- The block has forty stores to the frame.
/-- The code computes the eight places of the entry. -/
theorem places (h : At p sp T I cell guard base r (live r T I cell) 96#64 t)
    (entry : Span p.readable (r 11) 32) :
    CheckedArrives p t (fun u => At p sp T I cell guard base r (ready r T I sp cell) 464#64 u ∧
      Locs T.size (sp + 40#64) 8 u.mem ∧ Changes (spots sp [(8#64, 64)]) t.mem u.mem) := by
  have env := h.env (h.world.linked .get)
  have point := h.point
  have keepH := h
  rv_tap_open point env t here coreRV64SignatureCacheGet as q mem top kept change code ex
  have r8 : q 8 = r 11 := kept 8 (by decide)
  have r21 : q 21 = T.place := kept 21 (by decide)
  have byte (k : Nat) (lt : k < 32) : DataAccess p.readable (r 11 + BitVec.ofNat 64 k) 1 :=
    ⟨Nat.mod_one _, entry.field k 1 (by omega)⟩
  have first : DataAccess p.readable (r 11) 1 := by simpa using byte 0 (by decide)
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have done : Changes (spots sp [(8#64, 64)]) mem mem := .refl
  have locs : Locs T.size (sp + 40#64) 0 mem := .nil
  rv_window code ex
  simp only [r8, top]
  rv_loads [first, byte _ (by decide)]
  iterate 12
    rv_hold env done code ex here coreRV64SignatureCacheGet locs with [r8, r21, top] :=
      locs.skip (.atOffsets _ (by decide))
  have sizeAt := (h.world.within done (by decide)).fields.sizeAt
  replace sizeAt : readLE _ (T.place + 232) 4 = word T.size := sizeAt
  have sizeLoad : DataAccess p.readable (T.place + 232) 4 :=
    h.world.load 232#64 4 (by decide) (by decide)
  simp only [r8, r21, top, sizeAt]
  rv_loads [sizeLoad, byte _ (by decide), env.get (by decide)]
  iterate 3
    rv_hold env done code ex here coreRV64SignatureCacheGet locs with [r8, r21, top] :=
      locs.push (by decide) (by rw [BitVec.add_assoc]; rfl) (scaled small pos (read_four _ _)) small
  simp only [r8, top]
  rv_loads [byte _ (by decide)]
  iterate 12
    rv_hold env done code ex here coreRV64SignatureCacheGet locs with [r8, r21, top] :=
      locs.skip (.atOffsets _ (by decide))
  simp only [r8, top]
  rv_loads [byte _ (by decide), env.get (by decide)]
  iterate 3
    rv_hold env done code ex here coreRV64SignatureCacheGet locs with [r8, r21, top] :=
      locs.push (by decide) (by rw [BitVec.add_assoc]; rfl) (scaled small pos (read_four _ _)) small
  simp only [r8, top]
  rv_loads [byte _ (by decide)]
  iterate 8
    rv_hold env done code ex here coreRV64SignatureCacheGet locs with [r8, r21, top] :=
      locs.skip (.atOffsets _ (by decide))
  have slotsAt := (h.world.within done (by decide)).fields.slotsAt
  replace slotsAt : readLE _ (T.place + 208) 8 = T.slots := slotsAt
  simp only [r21, top, slotsAt]
  rv_loads [h.world.load 208#64 8 (by decide) (by decide), env.get (by decide)]
  rv_hold env done code ex here coreRV64SignatureCacheGet locs with [r8, r21, top] :=
    locs.push (by decide) (by rw [BitVec.add_assoc]; rfl) (scaled small pos (read_four _ _)) small
  simp only [top]
  refine Env.hold env done (by decide) (by decide)
    (locs.push (by decide) (by rw [BitVec.add_assoc]; rfl) (scaled small pos (read_four _ _)) small)
    fun heap done locs => ?_
  refine ⟨_, .refl, keepH.write quiet_moving ⟨rfl, ?_, ?_⟩ done (by decide), locs, done⟩
  · exact top
  · rv_writes kept with [put_apply, ready, live]

end BtcLean.Impl.ISA.RV64.CacheLookup
