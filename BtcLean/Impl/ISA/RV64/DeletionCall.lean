import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Spend.DeletionWalk
import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.ExecuteOpEndAny

/-!
  # The addresses of one RV64 findAndDelete call

  The caller chooses the stack pointer, the two slices and the return link.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The addresses that the caller chooses for one call. -/
structure Call where
  /-- The base of the 120-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link of the call. -/
  back : Word
  /-- The first byte of the script. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The first byte of the pattern. -/
  ptr : Word

end BtcLean.Impl.ISA.RV64.Deletion
