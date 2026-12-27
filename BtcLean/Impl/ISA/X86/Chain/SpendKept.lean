import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinSpend
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinLost
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.BtcdSpentPush
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # What btcd's connectTransaction keeps on its stack on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the function keeps on its stack during the loop over the inputs. The pointers to the
inputs start at `d`. -/
structure SpendKept (u : Nat → Word) (height len : Nat) (d p : Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  count : readLE m (u 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 len
  /-- The pointers. -/
  ins : readLE m (u 4 + 18446744073709551584#64) 8 = d
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = u 0
  /-- The transaction. -/
  tx : readLE m (u 4 + 16#64) 8 = u 3
  /-- The height. -/
  at_ : readLE m (u 4 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 4 + 32#64) 8 = u 7
  /-- The map of the view. -/
  map : readLE m (u 0) 8 = p

end BtcLean.Impl.ISA.X86.Chain
