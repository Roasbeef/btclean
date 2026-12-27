import BtcLean.Block.Block
import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # The orphan pool of btcd in memory

  An orphan is a block whose parent is not known. btcd keeps up to 100 of them for up to an hour.
  The proofs about ProcessBlock do not look inside the two maps of the pool. They only use a
  relation between the memory and the blocks in the pool.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The orphans in a pool: the address of the structure btcutil.Block and the block, by its
hash. -/
abbrev Orphans : Type := Hash256 → Option (Word × BtcLean.Block)

/-- How btcd stores the orphans. -/
structure OrphanView where
  /-- The parts of the code. -/
  Part : Type
  /-- The code of the functions that work on the pool. -/
  code : Part → CodeImage
  /-- The pool of the BlockChain at `b` has the orphans `P`. The parts that can change lie in the
  ranges `os`. All other parts are inputs. -/
  holds : (S : Given) → (m : Memory) → (b : Word) → (os : List (Word × Nat)) → (P : Orphans) →
    Prop
  /-- A call takes at most this much from the heap. -/
  cost : Nat
  /-- The functions need this much stack. -/
  deep : Nat

end BtcLean.Impl.ISA.RV64.Go
