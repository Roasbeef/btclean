import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankStep
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelectRow
import BtcLean.Impl.ISA.RV64.ExecuteSigningSequenceStep
import BtcLean.Impl.ISA.Spend.SigningCopy

/-!
  # The addresses of a transaction copy in RV64 calcSignatureHash

  The routine edits a private copy of the transaction in its frame of 240
  bytes. This module names everything that the edits may write.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (signingWrite blankRow)
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)
open BtcLean.Impl.ISA.Spend (rowAt RowEdit store_point)

/-- The addresses and sizes of one working copy. -/
abbrev Copy := Spend.Signing.Copy

/-- The frame with the argument slots, and the two arrays. -/
def Copy.writes (c : Copy) : List (Word × Nat) := (c.sp, 296) :: c.rows

end BtcLean.Impl.ISA.RV64.Legacy
