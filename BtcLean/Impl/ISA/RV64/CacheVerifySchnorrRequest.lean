import BtcLean.Impl.ISA.RV64.CacheSchnorrMain
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrSites

/-!
  # A call of the caching Schnorr verifier on RV64

  The request lists the code, the stack, the checker with its cache and the
  operands that the function needs.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheVerify (block Stack Texts Refers)
open Core (CacheSeat)
open Hasher
open ShaReply (argument)
open StackBlock (Foreign)

/-- A call of the function. The stack pointer is `sp` after the prologue. -/
structure Request (p : Permissions) (sp cell : Word) (s : State) (seat : CacheSeat)
    (cache : SignatureCache) (this data pub hash : Word) (digest key sig : List UInt8) :
    Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 112#64
  /-- The code is mapped. -/
  texts : Texts routine CacheSchnorr.routine p s.mem
  /-- The stack block may be used. -/
  stack : Stack p sp
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the checker. -/
  thisArg : s.regs 10 = this
  /-- A1 is the start of the signature. -/
  sigArg : s.regs 11 = data
  /-- A2 is its length. -/
  lenArg : s.regs 12 = word sig.length
  /-- A3 is the key. -/
  keyArg : s.regs 13 = pub
  /-- A4 is the signature hash. -/
  hashArg : s.regs 14 = hash
  /-- The global offset table entry of the guard is a caller range. -/
  got : Foreign p.readable block sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE s.mem 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign p.readable block sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The checker and its cache. -/
  held : Refers p block sp cell this seat cache s.mem
  /-- The signature hash is a caller range. -/
  hashArea : Foreign p.readable block sp hash 32
  /-- Its bytes. -/
  hashBytes : argument s.mem hash 32#64 = digest
  /-- The signature is short. -/
  short : sig.length < 2 ^ 32
  /-- Its bytes are a caller range. -/
  sigArea : Foreign p.readable block sp data sig.length
  /-- They are the signature. -/
  sigBytes : argument s.mem data (word sig.length) = sig
  /-- The key is a caller range. -/
  keyArea : Foreign p.readable block sp pub 32
  /-- Its bytes. -/
  keyBytes : argument s.mem pub 32#64 = key

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
