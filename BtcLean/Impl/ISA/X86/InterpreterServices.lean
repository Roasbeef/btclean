import BtcLean.Impl.ISA.X86.InterpreterCheck
import BtcLean.Impl.ISA.X86.InterpreterHash
import BtcLean.Impl.ISA.X86.InterpreterEnterCode
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterNumeric

/-!
  # What EvalScript needs from its surroundings

  The opcodes call library functions and read tables of the program. This
  names all of them in one place.

  Checked claims:
  * The jump table is still in place at every state of the interpreter.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Secp256k1 (Point)

/-- The library functions and the tables behind the opcodes. -/
structure Services (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    Prop where
  /-- The SHA-256 functions. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The RIPEMD-160 and SHA-1 functions. -/
  ripemd : lib.Covers (CoreShortHash.library p)
  /-- The comparison of two byte ranges. -/
  compare : lib.Covers (compareLibrary p)
  /-- The curve functions. -/
  secp : lib.Covers (secpLibrary p encode pair)
  /-- Their encodings can be read back. -/
  faithful : Faithful encode pair
  /-- The two answer vectors have been initialised. -/
  answers : Answers p H S base
  /-- The jump table of the opcodes. -/
  table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch base
  /-- It can be read. -/
  tableRead : UserSpan p.readable coreAMD64EvalDispatchBase 432
  /-- It is in use. -/
  tableOwned : H.Owned base coreAMD64EvalDispatchBase coreAMD64EvalDispatch.size
  /-- It is not on the stack. -/
  tableAway : Apart S (coreAMD64EvalDispatchBase, coreAMD64EvalDispatch.size)
  /-- The helpers of the opcodes. -/
  helpers : StackHelpers p base
  /-- The guard bytes of the static vectors are set. -/
  statics : ∀ g ∈ staticGuards, readLE base (evalEntry + g) 1 = 1 ∧
    UserSpan p.readable (evalEntry + g) 1 ∧ H.Owned base (evalEntry + g) 1 ∧
    Apart S (evalEntry + g, 1)
  /-- The functions and the data of the arithmetic opcodes. -/
  numeric : Numeric p H S base

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {mine : List (Word × Nat)} {k : Nat} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The contracts and the code of the hash functions. -/
theorem Services.hashes (h : Services p H lib S base encode pair) : HashCode p lib base :=
  ⟨h.sha, h.ripemd, h.helpers⟩

/-- The jump table is still mapped. -/
theorem Services.dispatch (h : Services p H lib S base encode pair)
    (work : HeapWork H S base m mine k) :
    Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m :=
  work.keeps.mapped h.tableOwned (Clear.apart (List.forall_mem_singleton.mpr h.tableAway)) h.table

end BtcLean.Impl.ISA.X86.Interpreter
