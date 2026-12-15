import BtcLean.Impl.ISA.Spend.TxCopyOutputMemory
import BtcLean.Impl.ISA.RV64.ExecuteCloneWords

/-!
  # Byte provenance of copied transaction records

  Checked claims:
  * Disjoint full-word transfers carry every source byte, including padding.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Each byte in the copied record comes from the same offset of the original record. -/
theorem copiedByte {src dst : Word} {n j : Nat} (fit : n ≤ 36)
    (away : DisjointRead dst (8 * n) src (8 * n)) (lt : j < 8 * n) :
    copyVerifier m src dst n (dst + word j) = m (src + word j) :=
  Spend.TxCopy.cloneBytes (copyVerifier_slot m n fit away) lt

end BtcLean.Impl.ISA.RV64.Execute
