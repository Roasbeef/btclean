import BtcLean.Impl.ISA.BlockRules.CoinTable
import BtcLean.Impl.ISA.X86.Chain.Go.Program
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # What btcd's checkBIP0030 keeps for the outputs of one transaction on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- What it keeps in the loop over the outputs of the transaction with the number `i`. -/
structure RepeatBody (x a : Word) (count i : Nat) (tx : Tx) (m : Memory) : Prop where
  /-- The number of the transaction. -/
  index : readLE m (x + 18446744073709551504#64) 8 = BitVec.ofNat 64 i
  /-- The number of transactions. -/
  size : readLE m (x + 18446744073709551512#64) 8 = BitVec.ofNat 64 count
  /-- The transactions. -/
  list : readLE m (x + 18446744073709551536#64) 8 = a
  /-- The number of its outputs. -/
  outs : readLE m (x + 18446744073709551496#64) 8 = BitVec.ofNat 64 tx.body.outputs.val.length
  /-- Its id. -/
  id : Symbolic.Bytes m (x + 18446744073709551364#64) tx.txid.bytes

end BtcLean.Impl.ISA.X86.Chain
