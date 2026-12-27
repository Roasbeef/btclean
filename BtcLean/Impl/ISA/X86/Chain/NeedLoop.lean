import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedPlaces

/-!
  # What btcd's findInputsToFetch keeps for its loops on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the function keeps for its loops: the transaction and the input at which it looks. The
pointers to the inputs start at `z`. -/
structure NeedLoop (x a z : Word) (len i count j : Nat) (m : Memory) : Prop where
  /-- The number of transactions without the coinbase. -/
  most : readLE m (x + 18446744073709551184#64) 8 = BitVec.ofNat 64 (len - 1)
  /-- The number of the transaction. -/
  index : readLE m (x + 18446744073709551152#64) 8 = BitVec.ofNat 64 i
  /-- The pointers to the transactions without the coinbase. -/
  place : readLE m (x + 18446744073709551552#64) 8 = a + 8#64
  /-- The number of its inputs. -/
  inputs : readLE m (x + 18446744073709551176#64) 8 = BitVec.ofNat 64 count
  /-- The number of the input. -/
  number : readLE m (x + 18446744073709551168#64) 8 = BitVec.ofNat 64 j
  /-- The pointers to the inputs. -/
  cells : readLE m (x + 18446744073709551544#64) 8 = z

end BtcLean.Impl.ISA.X86.Chain
