import BtcLean.Impl.ISA.X86.BtcdDecode.DecodeTables
import BtcLean.Impl.ISA.X86.BtcdDecode.Tables
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The comparison of two interface values in btcd on x86-64

  Checked claims:

  * `leads_interfaceEqual`: the comparison of two errors that have only a text
    compares the pointers.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The function compares the pointers in RBX and RCX. RAX has the method table. -/
theorem leads_interfaceEqual (code : Linked G.p BtcdDecodeAMD64.image m) (tables : DecodeTables G S)
    (ready : Ready G S r m [] [] (G.deep + 56) 0) (table : r 0 = errorStringTable) :
    Leads G.p G.lib ⟨btcdAMD64InterfaceEqualBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64InterfaceEqualBase, r, f, m, fs⟩ [] 0 fun q _ =>
        (q 0).setWidth 8 = if r 3 = r 1 then 1#8 else 0#8) := by
  have shown : Shown (reads G.p) 8 (0xafc4a0#64, 32) := tables.errors.shown
  have own : Within S.I (0xafc4a0#64, 32) := tables.errors.constant.own
  have shown' : Shown (reads G.p) 8 (0x9e7ac0#64, 48) := tables.errorType.shown
  have own' : Within S.I (0x9e7ac0#64, 48) := tables.errorType.constant.own
  have type : readLE S.start 0xafc4a8#64 8 = 0x9e7ac0#64 :=
    tables.errors.constant.read 8 8 _ (by decide)
  have equal : readLE S.start 0x9e7ad8#64 8 = 0xaf4688#64 :=
    tables.errorType.constant.read 24 8 _ (by decide)
  have direct : readLE S.start 0x9e7ad4#64 1 = 0x29#64 :=
    tables.errorType.constant.read 20 1 _ (by decide)
  replace table : r 0 = 0xafc4a0#64 := table
  xgo_start 48
  xgo_run
  xgo_return
  have low (w : Word) (b : BitVec 8) : (blend 8 w b).setWidth 8 = b := by
    unfold blend
    rw [ite_eq_right (by decide)]
    ext i lt
    simp
  rw [low]
  exact if_congr eq_comm rfl rfl

end BtcLean.Impl.ISA.X86.BtcdDecode
