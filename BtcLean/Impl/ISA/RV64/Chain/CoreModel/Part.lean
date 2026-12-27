import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Kept
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Shared
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeLive

/-!
  # The type `Part`

  This type belongs to `Library.lean`:
  one library with all outside functions of Core's block validation.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Copied Data HeapService heapLibrary)
open CoreSha (Back)
open Wide

/-- The contracts. -/
inductive Part where
  /-- `memcpy` and `memset`. -/
  | bytes
  /-- `memmove`, `memcmp` and `__clzdi2`. -/
  | moves
  /-- `memcmp`. -/
  | compare
  /-- The allocator. -/
  | heap
  /-- `strlen`. -/
  | text
  /-- The tree functions. -/
  | tree
  /-- The hash functions. -/
  | sha
  /-- The double hash of pairs. -/
  | pairs
  /-- The functions that make a message. -/
  | makers
  /-- The clock. -/
  | clock
  /-- `tinyformat::format<int>`. -/
  | format
  /-- The growth policy of a hash table. -/
  | growth
  /-- The string streams. -/
  | streams
  deriving DecidableEq

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
