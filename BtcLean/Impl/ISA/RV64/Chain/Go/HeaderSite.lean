import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze

/-!
  # The objects of btcd that hold the header chain

  The structure BlockChain points to the block index and to a view of the header
  chain with the most work. Both objects have a lock.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The BlockChain at `b` has its index at `i` and the view of the header chain
at `v`. -/
structure HeaderSite (G : Program) (S : Given) (b i v : Word) : Prop where
  /-- The pointers can be read. -/
  shown : Shown G.p.readable 8 (b + 160#64, 24)
  /-- No function changes them. -/
  own : Within S.I (b + 160#64, 24)
  /-- The pointer to the index. -/
  index : readLE S.start (b + 160#64) 8 = i
  /-- The pointer to the view. -/
  view : readLE S.start (b + 176#64) 8 = v
  /-- The program may write the index. -/
  object : Owned G.p.readable G.p.writable 8 (i, 64)
  /-- It may write the view. -/
  object' : Owned G.p.readable G.p.writable 8 (v, 32)
  /-- The index is not on the stack. -/
  off : Off G (i, 64)
  /-- The view is not on the stack. -/
  off' : Off G (v, 32)

end BtcLean.Impl.ISA.RV64.Go
