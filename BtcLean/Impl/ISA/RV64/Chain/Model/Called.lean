import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointRV64
import BtcLean.Impl.ISA.BlockImages.BtcdContextRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdLockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.RV64.Chain.Model.Library
import BtcLean.Impl.ISA.RV64.Chain.Model.Votes

/-!
  # What a caller of a btcd function has prepared

  The theorems about btcd's functions share most of their assumptions. This
  structure lists them for the simple program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack
besides that of the library, and the cost of `calls` library calls. The bytes
`l` are its inputs. -/
structure Called (S : Given) (r : Nat → Word) (m : Memory) (l : List (BitVec 8))
    (spill depth calls : Nat) : Prop where
  /-- The jumps to the library. -/
  jumps : Linked simple.p BtcdJumpsRV64.image m
  /-- The functions of the package workmath. -/
  work : Linked simple.p BtcdWorkRV64.image m
  /-- The header checks. -/
  header : Linked simple.p BtcdHeaderRV64.image m
  /-- The functions for sizes. -/
  sizes : Linked simple.p BtcdSizesRV64.image m
  /-- The functions of the package time. -/
  time : Linked simple.p BtcdTimeRV64.image m
  /-- The methods of a BlockChain. -/
  context : Linked simple.p BtcdContextRV64.image m
  /-- The checkpoint functions. -/
  checkpoint : Linked simple.p BtcdCheckpointRV64.image m
  /-- `maybeAcceptBlockHeader`. -/
  accept : Linked simple.p BtcdAcceptRV64.image m
  /-- The block index. -/
  index : Linked simple.p BtcdIndexRV64.image m
  /-- The views of chains. -/
  view : Linked simple.p BtcdViewRV64.image m
  /-- The locks. -/
  lock : Linked simple.p BtcdLockRV64.image m
  /-- The choice of the best chain. -/
  best : Linked simple.p BtcdBestRV64.image m
  /-- The functions that count the votes about soft forks. -/
  voting : VoteInput simple S
  /-- Their contracts and constants. -/
  periods : PeriodLibs simple S indexMaps states 0x5de560#64 logObject 0x2bb4a0#64 traceFunction
  /-- The type descriptors. -/
  types : BtcdTypes S
  /-- The types of the arguments of a log line. -/
  logTypes : LogTypes S
  /-- The logger. -/
  logger : Logger simple S 0xa77560#64 0x5de560#64 logObject 0x2bb4a0#64
  /-- Its method `Infof`. -/
  info : InfoLogger simple S 0xa77560#64 0x5de560#64 logObject 0x2bb590#64
  /-- The type of four arguments of a log line. -/
  four : Constant S btcdRV64FourValuesTypeBase btcdRV64FourValuesType
  /-- The type of a pointer to a node. -/
  pointer : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType
  /-- The type of the closure in `flushToDB`. -/
  closure : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType
  /-- The type of a list. -/
  list : Constant S btcdRV64ListTypeBase btcdRV64ListType
  /-- The type of a list element. -/
  element : Constant S btcdRV64ElementTypeBase btcdRV64ElementType
  /-- The entry for the method `Update` of a database. -/
  update : Constant S updateMethod.1 updateMethod.2
  /-- The tables of methods. -/
  tables : BtcdTables simple S
  /-- The global variables. -/
  globals : BtcdGlobals simple S
  /-- The function can start. -/
  ready : Ready simple S r m [(r 2 + 8#64, spill)] [] (simple.deep + depth) (calls * simple.fee)
  /-- It can also start if it writes up to a page behind its inputs. -/
  behind : ∀ n ≤ 0x1000, Ready simple S r m
    [(r 2 + 8#64, spill), (BitVec.ofNat 64 (0x0f001000 + l.length), n)] [] (simple.deep + depth)
    (calls * simple.fee)
  /-- The place for its arguments. -/
  spill : Owned simple.p.readable simple.p.writable 8 (r 2 + 8#64, spill)
  /-- Its inputs. -/
  holds : Holds S 0x0f001000 l
  /-- The page behind them is zero. -/
  zero : ∀ x, Hits (BitVec.ofNat 64 (0x0f001000 + l.length), 0x1000) x → m x = 0
  /-- It has words if the inputs end at a multiple of eight. -/
  words : l.length % 8 = 0 → ∀ n ≤ 0x1000,
    Owned simple.p.readable simple.p.writable 8 (BitVec.ofNat 64 (0x0f001000 + l.length), n)

end BtcLean.Impl.ISA.RV64.Chain.Model
