import BtcLean.Impl.ISA.X86.OpCheckSigImage

/-!
  # The library calls of btcd's CHECKSIG opcode on x86-64

  The proof of btcd's opcodeCheckSig covers the instructions of the txscript,
  wire and chainhash packages and of encoding/binary. This module lists the
  calls that remain: the Go runtime, the SHA-256 methods, errors.As and the
  secp256k1 package.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages

/-- The contracts of the remaining calls. Every call may use `d` bytes of
stack. From the heap a parser may take `fee`, a call of the digest `shaFee`,
the check of a signature `checkFee`, and errors.As `askFee`. -/
structure Calls (p : Permissions) (lib : Library) (H : GoHeap) (d fee shaFee checkFee askFee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The runtime moves bytes. -/
  copies : Copies p lib H
  /-- The runtime compares bytes. -/
  compares : Compares p lib H
  /-- The runtime allocates slices. -/
  slices : Slices p lib H d
  /-- The runtime allocates a SHA-256 digest and a signature hash. -/
  makes : GoType.Makes p lib H d
  /-- The runtime allocates the target of errors.As. -/
  targets : Targets p lib H d
  /-- The runtime converts a script error to an interface. -/
  boxes : Boxes p lib H d
  /-- The SHA-256 methods. -/
  sha : ShaWrites p lib H d shaFee
  /-- The pool of small buffers. -/
  pool : Wire.Pool p lib H d
  /-- The key parser accepts the SEC1 encodings. -/
  keys : SigParse.Parses p lib H d fee I start btcdAMD64ECDSAPubKeyParsesBase
    btcdAMD64ECDSAPubKeyParses keyParses
  /-- The signature parser accepts what the lax DER parser reads as two scalars
  in range. -/
  signatures : SigParse.Parses p lib H d fee I start btcdAMD64ECDSASignatureParsesBase
    btcdAMD64ECDSASignatureParses signatureParses
  /-- The check of an ECDSA signature. -/
  verifies : Ecdsa.Verifies p lib H d checkFee I start
  /-- The function errors.As. -/
  classifies : Classifies p lib H d askFee I start

end BtcLean.Impl.ISA.X86.OpCheckSig
