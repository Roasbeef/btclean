import BtcLean.Impl.ISA.X86.ConstructBlocks
import BtcLean.Impl.ISA.X86.SegwitVerifyNeeds

/-!
  # What btcd's CHECKSIG opcode needs for a witness program on x86-64

  For a version-zero witness program the opcode calls another constructor and
  another verify method than for a legacy script. This record collects what
  they need.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The code and the callees with `depth` bytes of stack below the frame of the
opcode. A library call for the signature hash takes at most `wireFee` from the
heap, and the ECDSA call at most `checkFee` with a signature cache that `C`
allows. -/
structure WitnessNeeds (p : Permissions) (lib : Library) (H : GoHeap)
    (depth wireFee checkFee : Nat) (I : Word → Prop) (start : Memory)
    (C : Word → Prop := (· = 0)) : Prop where
  /-- The constructor. -/
  constructor : Linked p I start (SigParse.Construct.here true, SigParse.Construct.text true)
  /-- The verify method has enough stack. -/
  verify : ∃ d, 8 + (208 + d) ≤ depth ∧ SegwitVerify.Needs p lib H d wireFee checkFee I
    start C

end BtcLean.Impl.ISA.X86.OpCheckSig
