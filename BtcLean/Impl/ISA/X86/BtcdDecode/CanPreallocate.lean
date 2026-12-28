import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Decode.SliceWords
import BtcLean.Impl.ISA.X86.BtcdDecode.DecodeTables
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadGlobals
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The function canPreallocateElements of btcd on x86-64

  The function compares a count with the bytes that are left. It lets btcd
  allocate all elements at once.

  Checked claims:

  * `leads_canPreallocate`: the function accepts the count if the bytes that
    are left are enough for so many elements of the smallest size. Otherwise it
    returns an error.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given count_ne_zero)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The function checks the count in RCX for elements of at least RDI bytes. -/
theorem leads_canPreallocate (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (code : Linked G.p BtcdDecodeAMD64.image m) {bs : List UInt8} {least : Nat}
    (ready : Ready G S r m [(r 4 + 8#64, 48)] [] G.deep 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (self : Shown (reads G.p) 8 (r 3, 40)) (off : Apart (r 3, 40) (r 4 + 8#64, 48))
    (table : r 0 = bufferReaderTable) (positive : 0 < least) (few : least < 256)
    (size : r 7 = BitVec.ofNat 64 least) (buffer : BufferAt G.base S m (r 3) bs) :
    Leads G.p G.lib ⟨btcdAMD64CanPreallocateBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CanPreallocateBase, r, f, m, fs⟩ [(r 4 + 8#64, 48)] 0 fun q _ =>
        if (r 1).toNat * least ≤ bs.length then (q 0).setWidth 8 = 1#8 ∧ q 3 = 0#64
        else (q 0).setWidth 8 = 0#8 ∧ q 3 ≠ 0#64) := by
  obtain ⟨d, len, cap, pos, buffer⟩ := buffer
  have shown : Shown (reads G.p) 8 (0xafc9a0#64, 32) := tables.reader.shown
  have own : Within S.I (0xafc9a0#64, 32) := tables.reader.constant.own
  have hash : readLE S.start 0xafc9b0#64 4 = 0x2e1b103c#64 :=
    tables.reader.constant.read 16 4 _ (by decide)
  replace table : r 0 = 0xafc9a0#64 := table
  obtain ⟨ptr, len', cap', off', sum, fit, low, text⟩ := buffer
  have eof : readLE S.start 0xf989b0#64 8 = 0xafc4a0#64 := gl.eof
  have unexpected : readLE S.start 0xf989c0#64 8 = 0xafc4a0#64 := gl.unexpected
  have errors_shown := gl.errors_shown
  have errors_own := gl.errors_own
  have left : BitVec.ofNat 64 len - BitVec.ofNat 64 pos = BitVec.ofNat 64 bs.length := by
    rw [← sum, Nat.add_comm, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  xgo_leaf
  have skirts := now.skirts
  simp only [List.cons_append, List.nil_append] at now
  go_hold own
  xgo_run
  rw [left, ite_eq_right (count_ne_zero (by omega) positive)]
  xgo_run
  rotate_left
  · exact count_ne_zero (by omega) positive
  have value : (BitVec.ofNat 64 bs.length / BitVec.ofNat 64 least).toNat = bs.length / least := by
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [value]
  by_cases fits : (r 1).toNat * least ≤ bs.length
  · rw [ite_eq_left ((Nat.le_div_iff_mul_le positive).mpr fits)]
    xgo_run
    xgo_return
    rw [ite_eq_left fits]
    exact ⟨rfl, trivial⟩
  rw [ite_eq_right fun no => fits ((Nat.le_div_iff_mul_le positive).mp no)]
  xgo_run
  by_cases none : bs.length = 0
  · rw [ite_eq_left (by rw [none])]
    xgo_run
    xgo_return
    rw [ite_eq_right fits]
    exact ⟨rfl, by decide⟩
  · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
    xgo_run
    xgo_return
    rw [ite_eq_right fits]
    exact ⟨rfl, by decide⟩

end BtcLean.Impl.ISA.X86.BtcdDecode
