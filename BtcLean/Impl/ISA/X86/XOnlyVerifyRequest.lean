import BtcLean.Impl.ISA.X86.XOnlyCall
import BtcLean.Impl.ISA.X86.XOnlyGlobals
import BtcLean.Impl.ISA.X86.XOnlyVerifyBlocks

/-!
  # A call of x86-64 XOnlyPubKey::VerifySchnorr

  The caller passes the key, the message and the signature with its
  length. All three lie outside the stack of the method.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher (user)
open StackBlock (Foreign)

/-- The stack block of the method and of its calls. -/
abbrev verifyZone : Word × Nat := zone 104

/-- A call of the method. The return link is at `sp + 104`. -/
structure VerifyRequest (p : Permissions) (sp : Word) (s : State) (key msg sig : Word) :
    Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = verifyBase
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 104#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code of the method is mapped. -/
  text : VerifyText p s.mem
  /-- The stack of the method and its calls. -/
  room : Room p sp 104 8
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : Globals p verifyZone sp s.fsBase s.mem
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 104#64) 8).toNat < 2 ^ 47
  /-- RDI is the key. -/
  keyArg : s.regs 7 = key
  /-- RSI is the message. -/
  msgArg : s.regs 6 = msg
  /-- RDX is the signature. -/
  sigArg : s.regs 2 = sig
  /-- RCX is its length. -/
  lenArg : s.regs 1 = 64
  /-- The key is a caller range. -/
  keyArea : Foreign (user p) verifyZone sp key 32
  /-- The message is a caller range. -/
  msgArea : Foreign (user p) verifyZone sp msg 32
  /-- The signature is a caller range. -/
  sigArea : Foreign (user p) verifyZone sp sig 64

end BtcLean.Impl.ISA.X86.XOnly
