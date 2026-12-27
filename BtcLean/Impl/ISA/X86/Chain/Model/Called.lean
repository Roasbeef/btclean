import BtcLean.Impl.ISA.X86.Chain.Model.Library
import BtcLean.Impl.ISA.X86.Chain.Model.Logging
import BtcLean.Impl.ISA.X86.Chain.Model.Saving

/-!
  # What a caller of a btcd function has prepared on x86-64

  The theorems about btcd's header functions share most of their assumptions. This
  structure lists them for the simple program.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds logObject)
open BtcLean.Impl.ISA.RV64.Go (Constant Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack
besides that of the library, and the cost of `calls` library calls. The bytes
`l` are its inputs. -/
structure Called (S : Given) (r : Nat → Word) (m : Memory) (l : List (BitVec 8))
    (spill depth calls : Nat) : Prop where
  /-- The machine code. -/
  code : AcceptCode simple m
  /-- The type descriptors. -/
  types : BtcdTypes S
  /-- The types of the arguments of a log line. -/
  logTypes : LogTypes S
  /-- The logger. -/
  logger : Logger simple S 0xfb1620#64 logTable logObject 0x77d420#64
  /-- Its method `Infof`. -/
  info : InfoLogger simple S 0xfb1620#64 logTable logObject 0x77d560#64
  /-- The type of four arguments of a log line. -/
  four : Constant S btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType
  /-- The type of a pointer to a node. -/
  pointer : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType
  /-- The type of the closure in `flushToDB`. -/
  closure : Constant S btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType
  /-- The entry for the method `Update` of a database. -/
  update : Constant S updateMethod.1 updateMethod.2
  /-- The tables of methods. -/
  tables : BtcdTables simple S
  /-- The global variables. -/
  globals : BtcdGlobals simple S
  /-- The function can start, and it may write up to a page behind its inputs. -/
  ready : ∀ n ≤ 0x1000, Ready simple S r m
    [(r 4 + 8#64, spill), (BitVec.ofNat 64 (0x0f001000 + l.length), n)] [] (simple.deep + depth)
    (calls * simple.fee)
  /-- The place for its arguments. -/
  spill : Owned (reads simple.p) (writes simple.p) 8 (r 4 + 8#64, spill)
  /-- Its inputs. -/
  holds : Holds S 0x0f001000 l
  /-- All inputs have small addresses. -/
  low : ∀ x, S.I x → x.toNat < 0x10000000

end BtcLean.Impl.ISA.X86.Chain.Model
