import BtcLean.Impl.ISA.RV64.Reserve
import BtcLean.Impl.ISA.Frame
import BtcLean.Impl.ISA.Spill

/-!
  # The Go write-barrier flush call on RV64

  An oversized request takes a separate path. The routine saves
  the remaining caller registers and calls the ABI wrapper before
  retrying the reservation.

  Checked claims:
  * For a nonwrapping request larger than the remaining space,
    the linked routine reaches the flush wrapper address with the saved
    register image and the actual continuation address.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.WriteBarrier hiding capacityRegs
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Barrier (Buffer)

set_option maxRecDepth 8192

variable {r : Nat → Word} {m : Memory}

/-- The remaining caller registers occupy consecutive eight-byte
slots between the saved link and the two saved arguments. -/
def words (r : Nat → Word) : List Word :=
  [5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30].map r

/-- The slow path writes the saved words in register order specified by the ABI helper. -/
def spills (r : Nat → Word) (m : Memory) : Memory :=
  Spill.save (r 2) 8 m (words r)

private theorem resume {pc : Word} {post : State → Prop}
    (valid : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (run : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m →
      Arrives ⟨pc, r, m⟩ post) :
    Arrives ⟨pc, r, m⟩ post := run valid

local macro "spillBlock " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current))

/-- The slow path saves the remaining registers in the allocated
frame and calls the pinned flush wrapper address. -/
theorem spill (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (safe : DisjointRead (r 2) 216 btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier.size) :
    Reaches ⟨btcdRV64GCWriteBarrierBase + 68, r, m⟩
      ⟨btcdRV64WBFlushABIBase, put r 1 (btcdRV64GCWriteBarrierBase + 118), spills r m⟩ := by
  suffices path : Arrives ⟨btcdRV64GCWriteBarrierBase + 68, r, m⟩
      (fun t => t = ⟨btcdRV64WBFlushABIBase, put r 1 (btcdRV64GCWriteBarrierBase + 118),
        spills r m⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  rv_block mapped
  iterate 23 spillBlock safe
  exact ⟨_, .refl, rfl⟩

variable {machine p start limit : Word}

/-- A nonwrapping request that does not fit forces a call to
the ABI wrapper address with all the spills and the return site intact. -/
theorem flush
    (mapped : Mapped btcdRV64GCWriteBarrierBase btcdRV64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 2)) 216 btcdRV64GCWriteBarrierBase
      btcdRV64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 2)) 216 (r 27) machine p start limit)
    (nowrap : start.toNat + (r 24).toNat < 2 ^ 64)
    (full : limit.toNat < start.toNat + (r 24).toNat) :
    let t := capacityRegs r p start limit
    Reaches ⟨btcdRV64GCWriteBarrierBase, r, m⟩
      ⟨btcdRV64WBFlushABIBase, put t 1 (btcdRV64GCWriteBarrierBase + 118),
        spills t (saved r m)⟩ := by
  dsimp only
  apply Relation.ReflTransGen.trans (capacity mapped textSafe buf)
  have jump : limit.toNat < (start + r 24).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt nowrap]
    exact full
  have savedCode := mappedSaved r mapped textSafe
  suffices branch : Arrives ⟨btcdRV64GCWriteBarrierBase + 38,
      capacityRegs r p start limit, saved r m⟩
      (fun t => t = ⟨btcdRV64GCWriteBarrierBase + 68, capacityRegs r p start limit, saved r m⟩) by
    obtain ⟨_, steps, rfl⟩ := branch
    exact steps.trans (spill savedCode textSafe)
  rv_block savedCode
  simp (config := { decide := true }) only [capacityRegs, put_apply, ↓reduceIte]
  rw [ite_eq_left (decide_eq_true jump)]
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.RV64.Barrier
