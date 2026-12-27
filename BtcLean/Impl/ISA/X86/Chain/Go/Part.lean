import BtcLean.Impl.ISA.RV64.Chain.Go.Part
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # Parts of a long function on x86-64

  The kernel walks through all bytes of a function each time it decodes an instruction. The
  proofs about a long function use its parts instead. Each part is an image of its own.

  Checked claims:
  * `loaded_part`: the parts of a loaded image are loaded.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- A part of a loaded image is loaded. -/
theorem loaded_part {p : Permissions} {i j : CodeImage} {m : Memory} (h : Loaded p i m) (off : Nat)
    (base : j.base = i.base + BitVec.ofNat 64 off)
    (same : (i.bytes.toList.drop off).take j.bytes.size = j.bytes.toList)
    (fit : off + j.bytes.size ≤ i.bytes.size) : Loaded p j m := by
  obtain ⟨bytes, room, may⟩ := h
  have at_ (k : Nat) :
      j.base + BitVec.ofNat 64 k = i.base + BitVec.ofNat 64 (off + k) := by
    rw [base, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun k lt => ?_, ?_, fun k lt => ?_⟩
  · rw [at_, bytes _ (by omega), getElem!_pos i.bytes _ (by omega), getElem!_pos j.bytes _ lt]
    have : j.bytes.toList[k]'(by simpa using lt) = i.bytes.toList[off + k]'(by simp; omega) := by
      simp only [← same, List.getElem_take, List.getElem_drop]
    simpa using this.symm
  · by_cases none : j.bytes.size = 0
    · have := j.base.isLt
      omega
    · rw [base, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · rw [at_]
    exact may _ (by omega)

end BtcLean.Impl.ISA.X86.Go
