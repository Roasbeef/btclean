import BtcLean.Impl.ISA.X86.CacheBase
import BtcLean.Impl.ISA.X86.XOnlyVerify

/-!
  # The base class below the caching Schnorr verifier on x86-64

  On a miss the caching verifier calls the function of the base class, which
  calls libsecp256k1. This is what these calls need from the caller.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher (user)
open StackBlock (Foreign)

/-- The stack block of the function and of all calls. The method of the key
needs its frame and 48 KiB below it. -/
abbrev deep : Word × Nat := (18446744073709502344#64, 49384)

/-- What the function of the base class needs. -/
structure Below (p : Permissions) (sp fs : Word) (m : Memory) (idle : List (Word × Nat))
    (this data pub hash : Word) : Prop where
  /-- The stack block. -/
  room : StackRoom p 49272 104 8 sp
  /-- The code of the base class. -/
  base : Mapped coreAMD64VerifySchnorrSignatureBase coreAMD64VerifySchnorrSignature m ∧
    UserSpan p.executable coreAMD64VerifySchnorrSignatureBase coreAMD64VerifySchnorrSignature.size
  /-- The code of the method of the key. -/
  verify : XOnly.VerifyText p m
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : XOnly.Globals p deep sp fs m
  /-- The two fields that the class adds are a caller range. -/
  object : Foreign (user p) deep sp (this + 40#64) 16
  /-- The key is a caller range. -/
  keyArea : Foreign (user p) deep sp pub 32
  /-- So is the signature hash. -/
  hashArea : Foreign (user p) deep sp hash 32
  /-- So is the signature. -/
  sigArea : Foreign (user p) deep sp data 64
  /-- The marks of the cache miss the data for libsecp256k1. -/
  idleContext : XOnly.Avoids idle
  /-- They miss the key. -/
  idleKey : Clear idle pub 32
  /-- They miss the signature hash. -/
  idleHash : Clear idle hash 32
  /-- They miss the signature. -/
  idleSig : Clear idle data 64

end BtcLean.Impl.ISA.X86.CacheVerifySchnorr
