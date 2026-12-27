import BtcLean.Impl.ISA.RV64.Decode.ArenaAt
import BtcLean.Impl.ISA.RV64.Decode.ChunkAt
import BtcLean.Impl.ISA.RV64.Decode.SliceWords

/-!
  # Lists of chunks of a script buffer of btcd on RV64

  Checked claims:

  * `BoxesAt` describes an array of pointers to chunks. It holds for the array of
    a script buffer.
  * `BoxesAt.same`: writes to other places keep the array.
  * `separate_pairs`: the ranges that a function may write do not meet.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {m heap : Memory} {p a : Word} {cs : List Chunk} {c : Chunk}

/-- The memory of all chunks of a list. -/
def chunkRanges (cs : List Chunk) : List (Word × Nat) := cs.flatMap Chunk.ranges

/-- The memory of the first chunk comes first. -/
theorem ranges_cons (c : Chunk) (cs : List Chunk) :
    chunkRanges (c :: cs) = c.ranges ++ chunkRanges cs := List.flatMap_cons

/-- The memory of two lists. -/
theorem ranges_append (cs ds : List Chunk) :
    chunkRanges (cs ++ ds) = chunkRanges cs ++ chunkRanges ds := List.flatMap_append

/-- The array at `p` has the addresses of the chunks. -/
def BoxesAt (m : Memory) : Word → List Chunk → Prop
  | _, [] => True
  | p, c :: cs => readLE m p 8 = c.box ∧ BoxesAt m (p + 8#64) cs

/-- The elements of an array give the description. -/
theorem boxes_at (h : ∀ i, ∀ lt : i < cs.length,
    readLE m (p + BitVec.ofNat 64 (8 * i)) 8 = cs[i].box) : BoxesAt m p cs := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, ih fun i lt => ?_⟩
    · have first := h 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero] at first
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]
      exact h (i + 1) (Nat.succ_lt_succ lt)

/-- The first pointers of the array. -/
theorem BoxesAt.front {ds : List Chunk} (h : BoxesAt m p (cs ++ ds)) : BoxesAt m p cs := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih => exact ⟨h.1, ih h.2⟩

/-- Writes to other places keep the array. -/
theorem BoxesAt.same (h : BoxesAt m p cs) (same : Same (p, 8 * cs.length) m heap) :
    BoxesAt heap p cs := by
  induction cs generalizing p with
  | nil => trivial
  | cons c cs ih =>
    rw [List.length_cons] at same
    have front : Part (p, 8) (p, 8 * (cs.length + 1)) := fun x hit =>
      Nat.lt_of_lt_of_le hit (by dsimp only; omega)
    refine ⟨(same.read front).trans h.1, ih h.2 fun x hit => same x ?_⟩
    have low : (x - (p + 8#64)).toNat < 8 * cs.length := hit
    have eq : x - p = x - (p + 8#64) + 8#64 := by bv_omega
    change (x - p).toNat < 8 * (cs.length + 1)
    rw [eq, BitVec.toNat_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by simp only [BitVec.toNat_ofNat]; omega)

/-- The function may write ranges that do not meet. -/
theorem separate_pairs {rs l : List (Word × Nat)} (h : Separate rs l) : rs.Pairwise Apart := by
  induction rs with
  | nil => exact .nil
  | cons s rs ih =>
    exact List.pairwise_cons.mpr ⟨fun t mem => h.1 t (List.mem_append_left _ mem), ih h.2⟩

end BtcLean.Impl.ISA.RV64.Decode
