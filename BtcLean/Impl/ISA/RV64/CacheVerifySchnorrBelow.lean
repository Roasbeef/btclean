import BtcLean.Impl.ISA.RV64.CacheBase
import BtcLean.Impl.ISA.RV64.XOnlyVerify

/-!
  # The base class below the caching Schnorr verifier on RV64

  On a miss the caching verifier calls the function of the base class, which
  calls libsecp256k1. This is what these calls need from the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open StackBlock (Foreign)

/-- The stack block of the function and of all calls. The method of the key
needs 144 bytes for its frame and 48 KiB below it. -/
abbrev deep : Word × Nat := (18446744073709502320#64, 49408)

/-- What the function of the base class needs. -/
structure Below (p : Permissions) (sp cell : Word) (m : Memory) (idle : List (Word × Nat))
    (this data pub hash : Word) : Prop where
  /-- The stack block is readable. -/
  read : Span p.readable (sp + deep.1) deep.2
  /-- It is writable. -/
  write : Span p.writable (sp + deep.1) deep.2
  /-- The code of the base class and of the method of the key. -/
  texts : ∀ R ∈ [CacheBase.schnorr, XOnly.verifyRoutine],
    Mapped R.base R.code m ∧ TextAccess p R.base R.code.size
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : XOnly.Globals p deep sp cell m
  /-- The two fields that the class adds are a caller range. -/
  object : Foreign p.readable deep sp (this + 40#64) 16
  /-- The key is a caller range. -/
  keyArea : Foreign p.readable deep sp pub 32
  /-- So is the signature hash. -/
  hashArea : Foreign p.readable deep sp hash 32
  /-- So is the signature. -/
  sigArea : Foreign p.readable deep sp data 64
  /-- The marks of the cache miss the data for libsecp256k1. -/
  idleContext : XOnly.Avoids idle
  /-- They miss the global offset table. -/
  idleGot : Clear idle 0xd04a98 8
  /-- They miss the key. -/
  idleKey : Clear idle pub 32
  /-- They miss the signature hash. -/
  idleHash : Clear idle hash 32
  /-- They miss the signature. -/
  idleSig : Clear idle data 64

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
