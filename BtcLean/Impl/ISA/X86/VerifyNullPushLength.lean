import BtcLean.Impl.ISA.X86.VerifyNullBuiltPush

/-!
  # The x86-64 OP_0 temporary uses one inline byte

  The first byte is zero. The prevector therefore cannot represent
  an indirect pointer to its own inline storage, whose low byte is
  nonzero.

  Checked claims:
  * The physical count word in the returned temporary is exactly one.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8} {array : Word}
  {origin start t done last : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- The one-byte OP_0 script returned by the builder has physical
size one in its inline prevector header. -/
theorem NullBuiltPush.pushLength
    (b : NullBuiltPush flags hash key array origin start t done last) :
    readLE last.mem (pushObject + 28) 4 = word 1 := by
  have store := b.pushed.returned.storage.2
  rw [b.pushed.returned.storage.1] at store
  rcases store with ⟨count, _⟩ | ⟨_, ptr⟩
  · exact count
  have first : last.mem pushObject = 0 := b.pushed.returned.bytes.contents 0 (by decide)
  have low : (readLE last.mem pushObject 8).truncate 8 = last.mem pushObject := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega) [readLE]
  rw [ptr, first] at low
  exact absurd low (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
