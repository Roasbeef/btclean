import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreEvalHelpers
import BtcLean.Impl.ISA.RV64.CoreEvalNumeric
import BtcLean.Impl.ISA.RV64.CoreEvalStatic
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary
import BtcLean.Impl.ISA.RV64.CoreHelperLinked
import BtcLean.Impl.ISA.RV64.CoreShortHashLibrary
import BtcLean.Impl.ISA.RV64.CoreTimelock

/-!
  # What EvalScript needs from its surroundings

  The opcodes call library functions and read tables of the program. This
  names all of them in one place.

  Checked claims:
  * The jump table is still in place at every state of the interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Secp256k1 (Point)

/-- The guards of the four static vectors of EvalScript. -/
def staticGuards : List Word :=
  [coreRV64ZeroGuard, coreRV64OneGuard, coreRV64FalseGuard, coreRV64TrueGuard]

/-- The library functions and the tables behind the opcodes. -/
structure Services (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    Prop where
  /-- The SHA-256 functions. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The RIPEMD-160 and SHA-1 functions. -/
  short : lib.Covers (CoreShortHash.library p)
  /-- The comparison of two byte ranges. -/
  compare : lib.Covers (compareLibrary p)
  /-- The curve functions. -/
  secp : lib.Covers (secpLibrary p encode pair)
  /-- Their encodings can be read back. -/
  faithful : Faithful encode pair
  /-- The two answer vectors have been initialised. -/
  answers : Answers p H S base
  /-- The jump table of the opcodes. -/
  table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch base
  /-- It can be read. -/
  tableRead : Span p.readable coreRV64EvalDispatchBase 432
  /-- It is in use. -/
  tableOwned : H.Owned base coreRV64EvalDispatchBase coreRV64EvalDispatch.size
  /-- It is not on the stack. -/
  tableAway : Apart S (coreRV64EvalDispatchBase, coreRV64EvalDispatch.size)
  /-- The helpers of the numeric opcodes. -/
  helpers : StackHelpers p base
  /-- The two timelock functions. -/
  timelocks : TimelockCode p base
  /-- The functions and the data behind the arithmetic opcodes. -/
  numeric : Numeric p H S base
  /-- The test of a guard. -/
  guards : lib.Covers (guardLibrary p)
  /-- The guard bytes of the static vectors are set. -/
  statics : ∀ g ∈ staticGuards, StaticWord p H S base g 1 1

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {mine : List (Word × Nat)} {k : Nat} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The jump table is still mapped. -/
theorem Services.dispatch (h : Services p H lib S base encode pair)
    (work : HeapWork H S base m mine k) :
    Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m :=
  work.keeps.mapped h.tableOwned (Clear.apart (List.forall_mem_singleton.mpr h.tableAway)) h.table

end BtcLean.Impl.ISA.RV64.CoreEval
