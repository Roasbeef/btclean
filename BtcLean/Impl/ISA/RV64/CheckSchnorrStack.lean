import BtcLean.Impl.ISA.RV64.WitnessHashCall
import BtcLean.Impl.ISA.StackBlock

/-!
  # The stack of RV64 CheckSchnorrSignature

  One block holds the frame of the function and the stack of all its
  calls.

  Checked claims:
  * Comparing offsets decides whether a range of the block may be used.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The stack block of the function and of all calls. The caching verifier has a
frame of 112 bytes. The method of the key needs 144 bytes for its frame and
48 KiB below it. -/
abbrev block : Word × Nat := (18446744073709502208#64, 49616)

/-- The stack that the function needs. -/
structure Stack (p : Permissions) (sp : Word) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The block is readable. -/
  read : Span p.readable (sp + block.1) block.2
  /-- The block is writable. -/
  write : Span p.writable (sp + block.1) block.2

variable {p : Permissions} {sp d : Word}

/-- A range of the block can be accessed. -/
theorem Stack.part {ok : Word → Prop} (h : Span ok (sp + block.1) block.2) (o : Word) (n : Nat)
    (fit : (o - block.1).toNat + n ≤ block.2) : Span ok (sp + o) n := by
  have := h.field (o - block.1).toNat n fit
  rwa [StackBlock.rebase block] at this

/-- A frame at an offset divisible by 16 is aligned. -/
theorem Stack.even (h : Stack p sp) (fit : d.toNat % 16 = 0) : (sp + d).toNat % 16 = 0 := by
  have := h.aligned
  rw [BitVec.toNat_add]
  omega

end BtcLean.Impl.ISA.RV64.CheckSchnorr
