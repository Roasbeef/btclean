import BtcLean.Impl.ISA.RV64.Decode.DecodeTables
import BtcLean.Impl.ISA.RV64.Decode.GoRest

/-!
  # The comparison of two interface values in btcd on RV64

  Checked claims:

  * `leads_interfaceEqual`: the comparison of two errors that have only a text
    compares the pointers.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function compares the pointers in X11 and X12. X10 has the method table. -/
theorem leads_interfaceEqual (code : Linked G.p BtcdDecodeRV64.image m) (tables : DecodeTables G S)
    (ready : Ready G S r m [] [] (G.deep + 48) 0) (table : r 10 = errorStringTable) :
    Leads G.p G.lib ⟨btcdRV64InterfaceEqualBase, r, m⟩
      (Returned G ⟨btcdRV64InterfaceEqualBase, r, m⟩ [] 0 fun q _ =>
        q 10 = if r 11 = r 12 then 1#64 else 0#64) := by
  have shown : Shown G.p.readable 8 (0x5e74a8#64, 32) := tables.errors.shown
  have own : Within S.I (0x5e74a8#64, 32) := tables.errors.constant.own
  have shown' : Shown G.p.readable 8 (0x4d0e80#64, 48) := tables.errorType.shown
  have own' : Within S.I (0x4d0e80#64, 48) := tables.errorType.constant.own
  have type : readLE S.start 0x5e74b0#64 8 = 0x4d0e80#64 :=
    tables.errors.constant.read 8 8 _ (by decide)
  have equal : readLE S.start 0x4d0e98#64 8 = 0x5df0c8#64 :=
    tables.errorType.constant.read 24 8 _ (by decide)
  have direct : readLE S.start 0x4d0e94#64 1 = 0x29#64 :=
    tables.errorType.constant.read 20 1 _ (by decide)
  replace table : r 10 = 0x5e74a8#64 := table
  go_start 48
  go_run
  go_return
  refine if_congr ⟨fun lt => ?_, fun eq => ?_⟩ rfl rfl
  · bv_omega
  · rw [eq, BitVec.sub_self]
    decide

end BtcLean.Impl.ISA.RV64.Decode
