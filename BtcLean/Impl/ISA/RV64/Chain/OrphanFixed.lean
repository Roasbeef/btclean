import BtcLean.Impl.ISA.RV64.Chain.BestLibs
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.OrphanBounds
import BtcLean.Impl.ISA.RV64.Chain.OrphanEntry
import BtcLean.Impl.ISA.RV64.Chain.OrphanRemoval
import BtcLean.Impl.ISA.RV64.Chain.ProcessGiven

/-!
  # What does not change in the loop of btcd's processOrphans

  Checked claims: none. This module has the conditions of the whole call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The call of processOrphans with the registers `u`. Each condition holds for the whole run. -/
structure OrphanFixed (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView)
    (E : OrphanEntry) (d g w : Word) (Z : SetView) (times : Nat → Prop) (u : Nat → Word) :
    Prop where
  /-- The functions for the best chain. -/
  libs : BestLibs G V C E.site.b g w
  /-- The functions for the orphans. -/
  orphans : OrphanLibrary G O E.site.b
  /-- The function that takes a block out of the pool. -/
  removal : OrphanRemoval G O E.site.b
  /-- The function that grows a slice. -/
  message : MessageLibrary G
  /-- The inputs of ProcessBlock. -/
  given : ProcessGiven G V C E.inputs E.site.b E.site.i E.site.v d g w Z times
  /-- The arithmetic on big numbers. -/
  math : BigArithmetic G
  /-- The conditions for one block and its bounds. -/
  bounds : OrphanBounds G V C E.inputs E.site.b E.site.i E.site.v E.coins.stored E.count E.nodes
    E.waiting E.most E.step
  /-- The type of a pointer to a hash. -/
  type : Within E.inputs.I (0x531280#64, 48)
  /-- It has eight bytes. -/
  size : readLE E.inputs.start 0x531280#64 8 = 8#64
  /-- There are not too many waiting blocks. -/
  few : E.waiting.length < 2 ^ 20
  /-- There is stack for the functions of the runtime. -/
  deep : G.deep + 1592 ≤ E.depth
  /-- There is stack for the function that removes an orphan. -/
  deepPool : O.deep ≤ E.depth
  /-- There is stack for the functions for the coins. -/
  deep' : C.deep + 1080 ≤ E.depth
  /-- The frame and the arguments of the function. -/
  frame : Owned G.p.readable G.p.writable 8 (E.site.sp, 256)
  /-- The lock of the BlockChain. -/
  lock : Owned G.p.readable G.p.writable 4 (E.site.b + 124#64, 24)
  /-- The fields of the waiting blocks. -/
  fields : ∀ o ∈ E.waiting, Owned G.p.readable G.p.writable 8 o.field
  /-- The flags fit in their four bytes. -/
  flags : E.flags.toNat < 2 ^ 32
  /-- The flag for a block whose work is not checked is not set. -/
  slow : E.flags &&& 1#64 = 0#64
  /-- The return address. -/
  ret : u 1 = E.ret
  /-- It is even. -/
  even : E.ret.toNat % 2 = 0
  /-- The stack pointer at the call. -/
  base : E.site.entry.base = u 2
  /-- The frame lies below it. -/
  top : u 2 = E.site.sp + 224#64
  /-- The goroutine. -/
  thread : u 27 = G.thread

end BtcLean.Impl.ISA.RV64.Chain
