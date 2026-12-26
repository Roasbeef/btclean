import BtcLean.Impl.ISA.LoopJob
import BtcLean.Impl.ISA.X86.TapStartRun

/-!
  # What verifyWitnessProgram needs for a tapscript in btcd's loop on x86-64

  Step calls verifyWitnessProgram for a Taproot output. For the script path the function
  parses the control block, checks the commitment, and prepares the engine for the script.
  This module lists the code, the callees and the stack for that call.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessTree (LeafTools)

/-- The code of verifyWitnessProgram, its callees and their stack. A call of the runtime may
use `f` bytes of stack, the scan of the script `less` bytes, and a call of a hash package `e`
bytes below the `low` bytes of the frames above it. The services accept lengths up to `most`.
The other numbers are bounds for the heap. -/
structure LeafNeeds (j : Job) (lib : Library) (f less low e fee pay most more : Nat) : Prop where
  /-- The code of the function. -/
  code : ∀ I m, j.extra I m →
    Linked j.p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram)
  /-- The control block and the hashes. -/
  build : ∀ I m, j.extra I m → BuildTools j.p lib j.H low I m e fee most
  /-- The commitment. -/
  tree : ∀ I m, j.extra I m → TreeTools j.p lib j.H I m e fee most
  /-- The scan of the script and its test. -/
  leaf : ∀ I m, j.extra I m → LeafTools j.p lib j.H less more I m
  /-- The constants of the last part. -/
  image : ∀ I m, j.extra I m → PayToHash.Image j.p I m
  /-- The error for an item that is too long. -/
  error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H f I m
  /-- The code that changes the main stack. -/
  stack : ∀ I m, j.extra I m → StackNeeds j.p lib j.H f I m
  /-- The runtime calls of the last part. -/
  calls : PayToHash.Calls j.p lib j.H f pay
  /-- With enough heap for one opcode the cache of the type assertion is valid. -/
  cached : ∀ m, j.fee ≤ j.H.room m → writerAssert.Cached j.p j.H m
  /-- No object lies at the address zero. -/
  zero : ¬j.p.readable 0
  /-- The stack covers the frames of the function and all callees. -/
  deep : 8 ≤ e ∧ e + 936 ≤ j.need ∧ 744 + less ≤ j.need ∧ 704 ≤ j.need ∧ 568 + f ≤ j.need

end BtcLean.Impl.ISA.X86.Loop
