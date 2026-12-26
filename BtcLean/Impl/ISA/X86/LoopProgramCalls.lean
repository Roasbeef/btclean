import BtcLean.Impl.ISA.X86.LoopProgramImage
import BtcLean.Impl.ISA.X86.LoopRuntime

/-!
  # The runtime calls of verifyWitnessProgram in btcd's script loop on x86-64

  Checked claims:
  * The image, these calls and the runtime of the loop give what the proof of
    verifyWitnessProgram needs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The runtime calls that the loop makes only for a witness program. A call uses at most
`d` bytes of the stack. -/
structure ProgramCalls (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) : Prop where
  /-- newobject for an array of three bytes. -/
  makes : ArrayRoutine p lib H (btcdAMD64Bytes3TypeBase, btcdAMD64Bytes3Type) 3 d
  /-- growslice for bytes. -/
  bytes : KeyHash.GrowsHeader p lib H d
  /-- growsliceBuf. -/
  buffers : KeyHash.GrowsBuffer p lib H d
  /-- moveSliceNoScan. -/
  copies : KeyHash.MovesSlice p lib H d
  /-- memmove. -/
  moves : Copies p lib H
  /-- growslice for the list of scripts. -/
  scripts : PayToHash.Grows p lib H d

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {I : Word → Prop} {m : Memory}

/-- What the function that builds a P2PKH script needs. -/
theorem ProgramImage.pay (h : ProgramImage p I m) (r : ProgramCalls p lib H f.stack) :
    KeyHash.Tools p lib H f.stack I m where
  code := h.codes _ (by simp [programCodes])
  object := h.codes _ (by simp [programCodes])
  grow := h.codes _ (by simp [programCodes])
  move := h.codes _ (by simp [programCodes])
  buffer := h.codes _ (by simp [programCodes])
  copy := h.codes _ (by simp [programCodes])
  header := h.header
  byte := h.byte
  makes := r.makes
  grows := r.bytes
  moves := r.moves
  buffers := r.buffers
  copies := r.copies

end BtcLean.Impl.ISA.X86.Loop
