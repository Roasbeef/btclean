import BtcLean.Impl.ISA.RV64.ExecuteWireHashCall

/-!
  # Two RV64 little-endian word store sites

  Checked claims:
  * The output index and sequence writers have identical 16-byte store blocks.
  * Each site inherits fetch and separation from the corresponding full method.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private def wordStores := isa_region btcdRV64WriteOutPointBuf 124 16

/-- Four consecutive byte stores to the serialization scratch buffer. -/
def wireWordCode := wordStores.val

/-- The output index and sequence store blocks coincide byte for byte. -/
theorem wireWordCode_eq :
    wireWordCode = ISA.region btcdRV64WriteOutPointBuf 124 16 ∧
    wireWordCode = ISA.region btcdRV64WriteTxInBuf 148 16 :=
  ⟨wordStores.property, (isa_region btcdRV64WriteTxInBuf 148 16).property⟩

/-- The outpoint writer supplies the entire first store block. -/
theorem wireIndexSite {dst : Word}
    (mapped : Mapped btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf m)
    (ex : TextAccess p btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size)
    (safe : DisjointRead dst 4 btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size) :
    let site := btcdRV64WriteOutPointBufBase + 124
    Mapped site wireWordCode m ∧ TextAccess p site wireWordCode.size ∧
    DisjointRead dst 4 site wireWordCode.size := by
  rw [wireWordCode_eq.1]
  exact ⟨region_mapped mapped 124 16, ⟨by decide, region_span ex.2 (off := 124)
    (len := 16) (by decide)⟩, region_apart safe (off := 124) (len := 16) (by decide)⟩

/-- The input writer supplies the entire second store block. -/
theorem wireSequenceSite {dst : Word}
    (mapped : Mapped btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf m)
    (ex : TextAccess p btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size)
    (safe : DisjointRead dst 4 btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size) :
    let site := btcdRV64WriteTxInBufBase + 148
    Mapped site wireWordCode m ∧ TextAccess p site wireWordCode.size ∧
    DisjointRead dst 4 site wireWordCode.size := by
  rw [wireWordCode_eq.2]
  exact ⟨region_mapped mapped 148 16, ⟨by decide, region_span ex.2 (off := 148)
    (len := 16) (by decide)⟩, region_apart safe (off := 148) (len := 16) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Execute
