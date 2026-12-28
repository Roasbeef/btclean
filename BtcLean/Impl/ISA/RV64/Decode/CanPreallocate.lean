import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Decode.DecodeTables
import BtcLean.Impl.ISA.RV64.Decode.ReadGlobals
import BtcLean.Impl.ISA.RV64.Decode.ReadLoop

/-!
  # The function canPreallocateElements of btcd on RV64

  The function compares a count with the bytes that are left. It lets btcd
  allocate all elements at once.

  Checked claims:

  * `leads_canPreallocate`: the function accepts the count if the bytes that
    are left are enough for so many elements of the smallest size. Otherwise it
    returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function checks the count in X12 for elements of at least X13 bytes. -/
theorem leads_canPreallocate (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeRV64.image m) {bs : List UInt8} {least : Nat}
    (ready : Ready G S r m [(r 2 + 8#64, 48)] [] G.deep 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (self : Shown G.p.readable 8 (r 11, 40)) (off : Apart (r 11, 40) (r 2 + 8#64, 48))
    (table : r 10 = bufferReaderTable) (some : 0 < least) (few : least < 256)
    (size : r 13 = BitVec.ofNat 64 least) (buffer : BufferAt G S m (r 11) bs) :
    Leads G.p G.lib ⟨btcdRV64CanPreallocateBase, r, m⟩
      (Returned G ⟨btcdRV64CanPreallocateBase, r, m⟩ [(r 2 + 8#64, 48)] 0 fun q _ =>
        if (r 12).toNat * least ≤ bs.length then q 10 = 1#64 ∧ q 11 = 0#64
        else q 10 = 0#64 ∧ q 11 ≠ 0#64) := by
  obtain ⟨d, len, cap, pos, buffer⟩ := buffer
  have shown : Shown G.p.readable 8 (0x5e7a00#64, 32) := tables.reader.shown
  have own : Within S.I (0x5e7a00#64, 32) := tables.reader.constant.own
  have hash : readLE S.start 0x5e7a10#64 4 = 0x2e1b103c#64 :=
    tables.reader.constant.read 16 4 _ (by decide)
  replace table : r 10 = 0x5e7a00#64 := table
  obtain ⟨ptr, len', cap', off', sum, fit, low, text⟩ := buffer
  have eof := gl.eof
  have unexpected := gl.unexpected
  have errors_shown := gl.errors_shown
  have errors_own := gl.errors_own
  have left : BitVec.ofNat 64 len - BitVec.ofNat 64 pos = BitVec.ofNat 64 bs.length := by
    rw [← sum, Nat.add_comm, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  go_leaf
  have skirts := now.skirts
  simp only [List.cons_append, List.nil_append] at now
  go_run
  rw [left, ite_eq_right (count_ne_zero (by omega) some)]
  go_run
  have small : ¬BitVec.ofNat 64 least = 0 := count_ne_zero (by omega) some
  have value : (quotient false (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 least)).toNat =
      bs.length / least := by
    rw [quotient, ite_eq_right small, ite_eq_right (by decide)]
    simp only [BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [value]
  by_cases fits : (r 12).toNat * least ≤ bs.length
  · rw [ite_eq_left ((Nat.le_div_iff_mul_le some).mpr fits)]
    go_run
    go_return
    rw [ite_eq_left fits]
    exact ⟨by rv_fact, by rv_fact⟩
  rw [ite_eq_right fun no => fits ((Nat.le_div_iff_mul_le some).mp no)]
  go_run
  by_cases none : bs.length = 0
  · rw [ite_eq_left (by rw [none])]
    go_run
    go_return
    rw [ite_eq_right fits]
    exact ⟨by rv_fact, by decide⟩
  · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
    go_run
    go_return
    rw [ite_eq_right fits]
    exact ⟨by rv_fact, by decide⟩

end BtcLean.Impl.ISA.RV64.Decode
