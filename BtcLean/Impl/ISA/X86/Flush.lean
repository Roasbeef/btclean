import BtcLean.Impl.ISA.X86.Reserve
import BtcLean.Impl.ISA.Spill

/-!
  # The Go write-barrier flush call on x86-64

  An oversized request takes a separate path. The routine spills
  twelve additional words and calls the ABI wrapper before
  retrying the reservation.

  Checked claims:
  * For a nonwrapping request larger than the remaining space,
    the linked routine reaches the flush wrapper address with the saved
    register image and the actual continuation address.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Barrier (Buffer)

set_option maxRecDepth 8192

variable {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The twelve slow-path spills start at offset zero and include
the helper's current RBP at offset 48. The caller's RBP was
already saved at offset 112. -/
def words (r : Nat → Word) : List Word :=
  [7, 0, 3, 1, 2, 6, 5, 8, 9, 10, 11, 15].map r

/-- The slow path writes the saved words in register order specified by the ABI helper. -/
def spills (r : Nat → Word) (m : Memory) : Memory :=
  Spill.save (r 4) 0 m (words r)

private theorem resume {pc : Word} {post : State → Prop}
    (valid : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (run : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m →
      Arrives ⟨pc, r, f, m, fs⟩ post) :
    Arrives ⟨pc, r, f, m, fs⟩ post := run valid

private theorem zeroPlus (a : Word) : 0 + a = a := BitVec.zero_add _
private theorem plusZero (a : Word) : a + 0 = a := BitVec.add_zero _

local macro "spillBlock " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     x86_block current
     try simp only [zeroPlus, plusZero]))

/-- The slow path spills twelve more words in the allocated
frame and calls the pinned flush wrapper address. -/
theorem spill (f : Flags) (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (safe : DisjointRead (r 4) 120 btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier.size) :
    Reaches ⟨btcdAMD64GCWriteBarrierBase + 77, r, f, m, fs⟩
      ⟨btcdAMD64WBFlushABIBase, put r 4 (r 4 - 8), f, store64 (spills r m) (r 4 - 8)
        (btcdAMD64GCWriteBarrierBase + 141), fs⟩ := by
  suffices path : Arrives ⟨btcdAMD64GCWriteBarrierBase + 77, r, f, m, fs⟩
      (fun t => t = ⟨btcdAMD64WBFlushABIBase, put r 4 (r 4 - 8), f, store64 (spills r m) (r 4 - 8)
        (btcdAMD64GCWriteBarrierBase + 141), fs⟩) by
    obtain ⟨_, steps, rfl⟩ := path
    exact steps
  x86_block mapped
  simp only [zeroPlus, plusZero]
  apply resume
  · apply mapped.afterStore
    intro i hi
    exact le_trans (by decide : 8 ≤ 120) (safe i hi)
  intro initial
  x86_block initial
  simp only [zeroPlus]
  iterate 11 spillBlock safe
  refine ⟨_, .refl, ?_⟩
  have first : r 4 + BtcLean.Impl.ISA.Tokenizer.word 0 = r 4 := BitVec.add_zero _
  rw [spills, words, List.map_cons, Spill.save, first]
  rfl

variable {machine p start limit : Word}

/-- A nonwrapping request that does not fit forces a call to
the ABI wrapper address with all the spills and the return site intact. -/
theorem flush (f : Flags)
    (mapped : Mapped btcdAMD64GCWriteBarrierBase btcdAMD64GCWriteBarrier m)
    (textSafe : DisjointRead (frame (r 4)) 120 btcdAMD64GCWriteBarrierBase
      btcdAMD64GCWriteBarrier.size)
    (buf : Buffer m (frame (r 4)) 120 (r 14) machine p start limit)
    (nowrap : start.toNat + (r 11).toNat < 2 ^ 64)
    (full : limit.toNat < start.toNat + (r 11).toNat) :
    let t := capacityRegs r p start
    Reaches ⟨btcdAMD64GCWriteBarrierBase, r, f, m, fs⟩
      ⟨btcdAMD64WBFlushABIBase, put t 4 (t 4 - 8),
        .compare true (start + r 11) limit,
        store64 (spills t (saved r m)) (t 4 - 8) (btcdAMD64GCWriteBarrierBase + 141), fs⟩ := by
  dsimp only
  apply Relation.ReflTransGen.trans (capacity f mapped textSafe buf)
  have jump : limit.toNat < (start + r 11).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt nowrap]
    exact full
  have savedCode := (framed r m).mapped textSafe mapped
  suffices branch : Arrives ⟨btcdAMD64GCWriteBarrierBase + 46,
        capacityRegs r p start, .compare true (start + r 11) limit, saved r m, fs⟩
      (fun t => t = ⟨btcdAMD64GCWriteBarrierBase + 77,
        capacityRegs r p start, .compare true (start + r 11) limit, saved r m, fs⟩) by
    obtain ⟨_, steps, rfl⟩ := branch
    exact steps.trans (spill _ savedCode textSafe)
  x86_block savedCode
  rw [above, ite_eq_left (decide_eq_true jump)]
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.Barrier
