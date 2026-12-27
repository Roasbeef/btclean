import BtcLean.Impl.ISA.X86.Chain.BtcdInputCheck

/-!
  # What the loop of btcd's CheckTransactionInputs keeps on its stack on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the loop keeps on the stack besides the arguments. The array of the inputs is at `d`. -/
structure InputSlots (x d : Word) (len : Nat) (m : Memory) : Prop where
  /-- The number of inputs. -/
  size : readLE m (x + 18446744073709551392#64) 8 = BitVec.ofNat 64 len
  /-- The array. -/
  list : readLE m (x + 18446744073709551600#64) 8 = d

end BtcLean.Impl.ISA.X86.Chain
