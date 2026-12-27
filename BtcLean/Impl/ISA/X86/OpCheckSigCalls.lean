import BtcLean.Impl.ISA.X86.OpCheckSigImage
import BtcLean.Impl.ISA.X86.SigCacheChecks

/-!
  # The library calls of btcd's CHECKSIG opcode on x86-64

  The proof of btcd's opcodeCheckSig covers the instructions of the txscript,
  wire and chainhash packages and of encoding/binary. This module lists the
  calls that remain: the Go runtime, the SHA-256 methods, errors.As and the
  secp256k1 package. With a signature cache that `C` allows the list also says
  that CheckSignature meets its contract for such caches. Without a cache this
  follows from the ECDSA verifier, so a caller need not say it.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages

/-- The contracts of the remaining calls. Every call may use `d` bytes of
stack. From the heap a parser may take `fee`, a call of the digest `shaFee`,
the check of a signature `checkFee`, and errors.As `askFee`. The signature cache
is one that `C` allows. -/
structure Calls (p : Permissions) (lib : Library) (H : GoHeap) (d fee shaFee checkFee askFee : Nat)
    (I : Word → Prop) (start : Memory) (C : Word → Prop := (· = 0)) : Prop where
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
  /-- With the code of the verifier, CheckSignature meets its contract for the
  caches that `C` allows. -/
  checks : Ecdsa.Needs p lib H d checkFee I start →
    SigCache.Checks p lib H (120 + d) checkFee I start C := by exact SigCache.checks_nil
  /-- The function errors.As. -/
  classifies : Classifies p lib H d askFee I start

/-- The calls for one cache give the calls for the caches that `C` allows, if
CheckSignature meets its contract for them. -/
theorem Calls.cached {p : Permissions} {lib : Library} {H : GoHeap}
    {d fee shaFee checkFee askFee : Nat} {I : Word → Prop} {start : Memory}
    {C' C : Word → Prop} (calls : Calls p lib H d fee shaFee checkFee askFee I start C')
    (checks : Ecdsa.Needs p lib H d checkFee I start →
      SigCache.Checks p lib H (120 + d) checkFee I start C) :
    Calls p lib H d fee shaFee checkFee askFee I start C where
  copies := calls.copies
  compares := calls.compares
  slices := calls.slices
  makes := calls.makes
  targets := calls.targets
  boxes := calls.boxes
  sha := calls.sha
  pool := calls.pool
  keys := calls.keys
  signatures := calls.signatures
  verifies := calls.verifies
  checks := checks
  classifies := calls.classifies

end BtcLean.Impl.ISA.X86.OpCheckSig
