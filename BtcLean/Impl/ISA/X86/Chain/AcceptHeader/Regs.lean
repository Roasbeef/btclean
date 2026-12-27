import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The registers and the local variables of `AcceptBlockHeader` in Core on x86-64

  Checked claims:
  * `status_byte`: a test of the lowest byte of a status tests its flags.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide

/-- The registers `u` and the memory `heap` while the function works with the header. The
registers were `r` at the start. -/
structure Regs (c : Word) (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 232#64
  /-- The frame pointer. -/
  u5 : u 5 = r 4 - 8#64
  /-- The `ChainstateManager`. -/
  u3 : u 3 = c
  /-- The header. -/
  u12 : u 12 = r 6
  /-- The place for the entry. -/
  u13 : u 13 = r 1
  /-- The block hash. -/
  u14 : u 14 = r 4 - 168#64
  /-- The table of all headers. -/
  u15 : u 15 = c + 2528#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The state. -/
  state : readLE heap (r 4 - 192#64) 8 = r 2
  /-- The proof of work of the whole chain was checked. -/
  checked : readLE heap (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64

/-- A test of the lowest byte of a status tests its flags. -/
theorem status_byte (m : Memory) (a : Word) {f : Nat} (small : f < 256) :
    (readLE m a 1).setWidth 8 &&& BitVec.ofNat 8 f = 0#8 ↔
      readLE m a 4 &&& BitVec.ofNat 64 f = 0#64 := by
  have low : (readLE m a 1).setWidth 8 = (readLE m a 4).setWidth 8 := by simp [readLE]
  have word : f % 18446744073709551616 = f := Nat.mod_eq_of_lt (by omega)
  have byte : f % 256 = f := Nat.mod_eq_of_lt small
  have whole : readLE m a 4 &&& BitVec.ofNat 64 f =
      ((readLE m a 4).setWidth 8 &&& BitVec.ofNat 8 f).setWidth 64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_setWidth]
    by_cases lt : i < 8
    · have part : ((readLE m a 4).toNat % 256).testBit i = (readLE m a 4).toNat.testBit i := by
        simpa [lt] using Nat.testBit_mod_two_pow (readLE m a 4).toNat 8 i
      simp [lt, BitVec.getElem_eq_testBit_toNat, word, byte, part]
    · have none : f.testBit i = false :=
        Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) (by decide)
          (by omega)))
      simp [BitVec.getElem_eq_testBit_toNat, word, none, lt]
  rw [low, whole]
  constructor <;> intro h
  · rw [h]
    rfl
  · simpa using congrArg (BitVec.setWidth 8) h

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
