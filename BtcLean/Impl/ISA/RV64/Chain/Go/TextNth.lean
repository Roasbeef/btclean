import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte

/-!
  # Any byte of a byte string

  Checked claims:
  * `Text.nth`: one byte of a byte string.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE readByte)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {d : Word} {xs : List UInt8} {i : Nat}

/-- One byte of a byte string. -/
theorem Text.nth (h : Text G S d xs) (lt : i < xs.length) :
    readLE S.start (d + BitVec.ofNat 64 i) 1 = BitVec.ofNat 64 xs[i].toNat := by
  have low := xs[i].toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readByte, h.value i lt, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]

end BtcLean.Impl.ISA.RV64.Go
