import BtcLean.Impl.ISA.X86.CacheEcdsaMain
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaSites

/-!
  # A call of the caching ECDSA verifier on x86-64

  The request lists the code, the stack, the checker with its cache and the
  operands that the function needs.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifyEcdsa

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache hasKeyLength)
open CacheVerify (block Texts Refers)
open Core (CacheSeat)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Foreign)

/-- A call of the function. The stack pointer is `sp` after the prologue, and
the return link is at `sp + 88`. -/
structure Request (p : Permissions) (sp : Word) (s : State) (seat : CacheSeat)
    (cache : SignatureCache) (this vec data pub hash : Word) (digest key sig : List UInt8) :
    Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 88#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped. -/
  texts : Texts routine CacheEcdsa.routine p s.mem
  /-- The stack block may be used. -/
  room : StackRoom p 4264 88 8 sp
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 88#64) 8).toNat < 2 ^ 47
  /-- RDI is the checker. -/
  thisArg : s.regs 7 = this
  /-- RSI is the vector of the signature. -/
  vecArg : s.regs 6 = vec
  /-- RDX is the key. -/
  keyArg : s.regs 2 = pub
  /-- RCX is the signature hash. -/
  hashArg : s.regs 1 = hash
  /-- The stack guard is a caller range. -/
  guard : Foreign (user p) (block 88) sp (s.fsBase + 40#64) 8
  /-- The checker and its cache. -/
  held : Refers p (block 88) sp (s.fsBase + 40#64) this seat cache s.mem
  /-- The signature hash is a caller range. -/
  hashArea : Foreign (user p) (block 88) sp hash 32
  /-- Its bytes. -/
  hashBytes : argument s.mem hash 32#64 = digest
  /-- The vector is a caller range. -/
  vecArea : Foreign (user p) (block 88) sp vec 16
  /-- The start of the signature. -/
  first : readLE s.mem vec 8 = data
  /-- The end of the signature. -/
  last : readLE s.mem (vec + 8#64) 8 = data + word sig.length
  /-- The signature is short. -/
  short : sig.length < 2 ^ 32
  /-- Its bytes are a caller range. -/
  sigArea : Foreign (user p) (block 88) sp data sig.length
  /-- They are the signature. -/
  sigBytes : argument s.mem data (word sig.length) = sig
  /-- The key has the length that its first byte announces. -/
  valid : hasKeyLength key = true
  /-- The key is a caller range. -/
  keyArea : Foreign (user p) (block 88) sp pub key.length
  /-- Its bytes. -/
  keyBytes : argument s.mem pub (word key.length) = key

end BtcLean.Impl.ISA.X86.CacheVerifyEcdsa
