import BtcLean.Impl.ISA.Core.SchnorrOperands
import BtcLean.Impl.ISA.X86.CacheCode
import BtcLean.Impl.ISA.X86.CacheVerifyRefers
import BtcLean.Impl.ISA.X86.CheckSchnorrTexts

/-!
  # The salts of the signature cache in a call of x86-64 CheckSchnorrSignature

  The checker of the caching class needs its code and the salts of the cache at
  the call. The output cache of the interpreter misses them.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat SchnorrPlaces outputCache)

/-- The checker and the salts of its signature cache at the call. The stack
guard is at `guard`. -/
structure Refers (p : Permissions) (sp guard : Word) (m : Memory) (P : SchnorrPlaces)
    (seat : CacheSeat) (cache : SignatureCache) : Prop where
  /-- The code is mapped. -/
  linked : ∀ k : CacheCode, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- The checker and the salts. -/
  held : CacheVerify.Refers p block sp guard P.this seat cache m
  /-- The output cache misses these fields. -/
  outputObject : Clear (outputCache P.exec) (P.this + 40#64) 16
  /-- It misses the salted contexts. -/
  outputContexts : Clear (outputCache P.exec) seat.place 208

end BtcLean.Impl.ISA.X86.CheckSchnorr
