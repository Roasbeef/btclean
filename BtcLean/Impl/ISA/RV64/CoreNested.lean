import BtcLean.Impl.ISA.RV64.CoreGuard

/-!
  # The frame of a callee inside the frame of its caller

  A caller states what it owns as offsets from its own stack pointer. The
  stores of a callee are offsets from a lower one.

  Checked claims:
  * Slots of a callee are slots of its caller at shifted offsets.
  * Slots of a frame miss every range that the whole frame misses.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open StackBlock (spots)

variable {sp a : Word} {os : List (Word × Nat)} {depth size n : Nat}

/-- Slots below a shifted stack pointer. -/
theorem spots_shift (sp d : Word) (os : List (Word × Nat)) :
    spots (sp + d) os = spots sp (os.map fun o => (d + o.1, o.2)) := by
  simp [spots, BitVec.add_assoc, Function.comp_def]

/-- Every listed slot is part of the frame. -/
theorem frame_parts (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 depth, depth + size) := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  have := Part.at_ (s := (sp - BitVec.ofNat 64 depth, depth + size))
    (o.1 + BitVec.ofNat 64 depth) o.2 (fit o own)
  rwa [BitVec.add_comm o.1, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this

/-- Slots of a frame miss a range that the whole frame misses. -/
theorem frame_clear (gap : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) a n)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    Clear (spots sp os) a n :=
  .apart (r := (a, n)) fun q mem =>
    (Apart.of_reads (r := (a, n)) gap).mono (frame_parts fit q mem)

/-- One slot of a frame is part of it. -/
theorem frame_part (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size) :
    Part (sp + o, n) (sp - BitVec.ofNat 64 depth, depth + size) :=
  frame_parts (os := [(o, n)]) (by simpa using fit) _ (by simp [spots])

end BtcLean.Impl.ISA.RV64.CoreSpend
