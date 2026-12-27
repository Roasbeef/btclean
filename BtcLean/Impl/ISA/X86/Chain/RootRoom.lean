import BtcLean.Impl.ISA.X86.Chain.BtcdMerkleLoop
import BtcLean.Impl.ISA.X86.Chain.BtcdTxHashCached
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessHashCached
import BtcLean.Impl.ISA.X86.Chain.Go.Boxes
import BtcLean.Impl.ISA.X86.Chain.RootCall

/-!
  # What btcd's merkle root relies on on x86-64

  These facts do not change during the run of the method calcMerkleRoot. The frame of
  the method has 96 bytes with the return address of the next callee. The place of the
  result and the slots of the arguments lie above the return address of the method.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers BoxAt boxCells)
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
  frame : Owned (reads G.p) (writes G.p) 8 (c.u 4 + 18446744073709551520#64, 96)
  /-- It is on the stack. -/
  below : (c.u 4 + 18446744073709551520#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (c.u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE c.start (c.u 4) 8)
  /-- The goroutine. -/
  thread : c.u 14 = G.thread
  /-- The zero register. -/
  zero : c.u 46 = 0#64 ∧ c.u 47 = 0#64
  /-- The store. -/
  store : Owned (reads G.p) (writes G.p) 8 (c.s, 32)
  /-- The place of the result and of the arguments. -/
  args : Owned (reads G.p) (writes G.p) 8 (c.u 4 + 8#64, 72)
  /-- The frame meets no other range. -/
  frame_away : Away (c.u 4 + 18446744073709551520#64, 96)
    [(c.s, 32), (c.u 4 + 8#64, 72), (c.u 4, 8)]
  /-- The store does not. -/
  store_away : Away (c.s, 32) [(c.u 4 + 8#64, 72), (c.u 4, 8)]
  /-- The caches do not meet the return address. -/
  cells_away : Away (c.u 4, 8) (boxCells c.bs)
  /-- The transactions. -/
  items : Pointers G.base S (BoxAt G.base S) c.a c.txs
  /-- Their addresses. -/
  bs : ∀ i < c.txs.length, c.bs[i]? = some (S.data (c.a + BitVec.ofNat 64 (8 * i)))
  /-- The number of transactions is a Go int. -/
  few : c.txs.length < 2 ^ 62
  /-- The transactions are not too long. -/
  short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32

end BtcLean.Impl.ISA.X86.Chain
