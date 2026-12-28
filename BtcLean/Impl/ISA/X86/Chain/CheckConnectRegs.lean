import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The registers at the head of the loop of btcd's checkConnectBlock on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers before the transaction `j`. The transactions before it have the signature
operation cost `sum` and the fees `fees`. -/
structure CheckConnectRegs (d : Word) (len j sum fees : Nat) (flags : Script.Flags)
    (q : Nat → Word) : Prop where
  /-- The pointers to the transactions. -/
  rows : q 0 = d
  /-- The number of transactions. -/
  count : q 3 = BitVec.ofNat 64 len
  /-- The number of the next transaction. -/
  index : q 2 = BitVec.ofNat 64 j
  /-- The flag for script hashes, in CL. -/
  hashes : (q 1).setWidth 8 = if flags.p2sh then 1#8 else 0#8
  /-- The flag for witnesses, in SIL. -/
  witness : (q 6).setWidth 8 = if flags.witness then 1#8 else 0#8
  /-- The sum of the fees. -/
  paid : q 8 = BitVec.ofNat 64 fees
  /-- The sum of the signature operation costs. -/
  total : q 9 = BitVec.ofNat 64 sum

end BtcLean.Impl.ISA.X86.Chain
