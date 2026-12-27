import BtcLean.Impl.ISA.RV64.Chain.BtcdMerkleLoop
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCached
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessHashCached
import BtcLean.Impl.ISA.RV64.Chain.RootCall

/-!
  # What btcd's merkle root relies on

  These facts do not change during the run of the method calcMerkleRoot.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.Symbolic
open Wide Go
open BtcLean.Serialize (Codec)

/-- The storage and the inputs of the method calcMerkleRoot. -/
structure RootRoom (G : Program) (S : Given) (c : RootCall) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The functions that hash. -/
  msg : MessageLibrary G
  /-- The types. -/
  types : BtcdTypes S
  /-- More types. -/
  types' : MerkleTypes S
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (c.sp, 88)
  /-- The store. -/
  store : Owned G.p.readable G.p.writable 8 (c.s, 32)
  /-- The place of the result and of the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (c.sp + 96#64, 72)
  /-- The frame meets no other range. -/
  frame_away : Away (c.sp, 88) [(c.s, 32), (c.sp + 96#64, 72)]
  /-- The store does not. -/
  store_away : Away (c.s, 32) [(c.sp + 96#64, 72)]
  /-- The transactions. -/
  items : Pointers G S (BoxAt G S) c.a c.txs
  /-- Their addresses. -/
  bs : ∀ i < c.txs.length, c.bs[i]? = some (S.data (c.a + BitVec.ofNat 64 (8 * i)))
  /-- The number of transactions is a Go int. -/
  few : c.txs.length < 2 ^ 62
  /-- The transactions are not too long. -/
  short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32

end BtcLean.Impl.ISA.RV64.Chain
