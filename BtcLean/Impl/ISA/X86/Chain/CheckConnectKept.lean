import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # What btcd's checkConnectBlock keeps on its stack on x86-64

  The function stores its arguments in the storage of the caller and its own values in its frame.
  The loop over the transactions does not change them.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The values that stay during the loop. The registers `u` are those at the entry. The pointers
to the transactions start at `d`, and the map of the view is at `p`. -/
structure CheckConnectKept (u : Nat → Word) (p d : Word) (len : Nat)
    (flags : Script.Flags) (m : Memory) : Prop where
  /-- The BlockChain. -/
  chain : readLE m (u 4 + 8#64) 8 = u 0
  /-- The node. -/
  node : readLE m (u 4 + 16#64) 8 = u 3
  /-- The block. -/
  block : readLE m (u 4 + 24#64) 8 = u 2
  /-- The view. -/
  view : readLE m (u 4 + 32#64) 8 = u 7
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 4 + 40#64) 8 = u 6
  /-- The map of the view. -/
  map : readLE m (u 7) 8 = p
  /-- The number of transactions. -/
  count : readLE m (u 4 + 18446744073709551432#64) 8 = BitVec.ofNat 64 len
  /-- The pointers to the transactions. -/
  rows : readLE m (u 4 + 18446744073709551520#64) 8 = d
  /-- The hash of the node. -/
  hash : readLE m (u 4 + 18446744073709551536#64) 8 = u 3 + 16#64
  /-- The place for the hash of the last block in the view. -/
  best : readLE m (u 4 + 18446744073709551504#64) 8 = u 7 + 8#64
  /-- The flags for the scripts. -/
  word : readLE m (u 4 + 18446744073709551428#64) 4 = (Spend.btcdFlagWord flags).zeroExtend 64
  /-- The flag for script hashes. -/
  hashes : readLE m (u 4 + 18446744073709551426#64) 1 = if flags.p2sh then 1#64 else 0#64
  /-- The flag for witnesses. -/
  witness : readLE m (u 4 + 18446744073709551425#64) 1 = if flags.witness then 1#64 else 0#64

end BtcLean.Impl.ISA.X86.Chain
