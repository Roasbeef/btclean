import BtcLean.Impl.ISA.RV64.Chain.Go.NewBoxes

/-!
  # The new list of a block

  The first call of btcd's Block.Transactions allocates an array of pointers and the
  btcutil.Tx structures. It stores the slice in the structure btcutil.Block.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The slice and the structures that the method makes. The array is at `d` and the
structures are at `bs`. All of them are new since the memory `m`. -/
structure NewTxList (G : Program) (S : Given) (m heap : Memory) (a d : Word) (bs : List Word)
    (txs : List Tx) : Prop where
  /-- The block has the slice. -/
  ptr : readLE heap (a + 72#64) 8 = d
  /-- It has the length. -/
  len : readLE heap (a + 80#64) 8 = BitVec.ofNat 64 txs.length
  /-- It has the capacity. -/
  cap : readLE heap (a + 88#64) 8 = BitVec.ofNat 64 txs.length
  /-- The flag is set. -/
  flag : readLE heap (a + 96#64) 1 = 1#64
  /-- The array is new. -/
  fresh : Fresh G m heap [] (d, 8 * txs.length)
  /-- It can be written. -/
  array : Owned G.p.readable G.p.writable 8 (d, 8 * txs.length)
  /-- The structures. -/
  boxes : NewBoxes G S m heap d bs txs
  /-- They do not meet the array. -/
  away : ∀ s ∈ boxRanges bs, Away s [(d, 8 * txs.length)]

end BtcLean.Impl.ISA.RV64.Go
