import BtcLean.Impl.ISA.Spend.TxCopyOutputMemory
import BtcLean.Impl.ISA.X86.ExecuteCloneRecord

/-!
  # Reading back the vector copy

  Checked claims:
  * Each stored byte is recovered by its word index and lane.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

/-- Each output byte in the sequence of paired stores is the original
source byte with the same relative offset. -/
theorem cloneByte {src dst : Word} {n j : Nat} (fit : n ≤ 36)
    (lt : j < 8 * n) :
    copyFields m src dst n (dst + word j) = m (src + word j) := by
  exact Spend.TxCopy.cloneBytes (copyFields_slot m src dst n fit) lt

end BtcLean.Impl.ISA.X86.Execute
