import BtcLean.Impl.ISA.X86.ParserNeeds

/-!
  # What the constructor of the btcd base verifier needs on x86-64

  NewBaseSigVerifier calls ParseBaseSigVerifier, which calls the parser of the
  signature and the key.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code of the two routines, and the parser with `depth` bytes of stack
below its frame. -/
structure Builds (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The code of NewBaseSigVerifier. -/
  constructor : Linked p I start (btcdAMD64NewBaseSigVerifierBase, btcdAMD64NewBaseSigVerifier)
  /-- The code of ParseBaseSigVerifier. -/
  verifier : Linked p I start (btcdAMD64ParseBaseSigVerifierBase, btcdAMD64ParseBaseSigVerifier)
  /-- The parser. -/
  parser : Needs p lib H depth fee I start

end BtcLean.Impl.ISA.X86.SigParse
