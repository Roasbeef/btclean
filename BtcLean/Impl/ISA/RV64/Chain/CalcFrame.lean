import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStore

/-!
  # The frame of CalcMerkleRoot in btcd on RV64

  The function CalcMerkleRoot has a frame of 152 bytes and keeps its arguments above
  it. The proof of its parts follows these places.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state of the function CalcMerkleRoot between two calls. It was entered at
`start` with the registers `u`. -/
structure CalcFrame (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (writes : List (Word × Nat)) (cost : Nat) (bs : List Word) (txs : List Tx)
    (hs more : List (Word × Nat)) (k : Nat) (m : Memory) : Prop where
  /-- The jumps between distant functions are loaded. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The functions are loaded. -/
  code : Linked G.p BtcdMerkleRV64.image m
  /-- The functions for sizes are loaded. -/
  sizes : Linked G.p BtcdSizesRV64.image m
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551464#64) (G.deep + 352)
    [(u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)]
    [(u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)] [] k m
  /-- The caches of the transactions. -/
  boxes : Boxes G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551464#64)
    [(u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 64)] bs txs hs more m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551464#64, 152)
  /-- The place of the result and of the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 64)
  /-- The return address of the caller. -/
  back : readLE m (u 2 + 18446744073709551464#64) 8 = u 1

end BtcLean.Impl.ISA.RV64.Chain
