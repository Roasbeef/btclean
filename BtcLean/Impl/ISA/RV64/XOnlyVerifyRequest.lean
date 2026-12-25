import BtcLean.Impl.ISA.RV64.XOnlyCall
import BtcLean.Impl.ISA.RV64.XOnlyGlobals
import BtcLean.Impl.ISA.RV64.XOnlyVerifyFrame

/-!
  # A call of RV64 XOnlyPubKey::VerifySchnorr

  The caller passes the key, the message and the signature with its
  length. All three lie outside the stack of the method.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word State)
open Hasher (Env)
open StackBlock (Foreign)

/-- The stack block of the method and of its calls. -/
abbrev verifyZone : Word × Nat := zone 144

/-- A call of the method. The stack pointer at entry is `sp + 144`. -/
structure VerifyRequest (p : Permissions) (sp cell : Word) (s : State) (key msg sig : Word) :
    Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = verifyBase
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 144#64
  /-- The code of the method is mapped. -/
  env : Env verifyRoutine p sp s.mem
  /-- The stack of the method and its calls. -/
  room : Room p sp 144
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : Globals p verifyZone sp cell s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the key. -/
  keyArg : s.regs 10 = key
  /-- A1 is the message. -/
  msgArg : s.regs 11 = msg
  /-- A2 is the signature. -/
  sigArg : s.regs 12 = sig
  /-- A3 is its length. -/
  lenArg : s.regs 13 = 64
  /-- The key is a caller range. -/
  keyArea : Foreign p.readable verifyZone sp key 32
  /-- The message is a caller range. -/
  msgArea : Foreign p.readable verifyZone sp msg 32
  /-- The signature is a caller range. -/
  sigArea : Foreign p.readable verifyZone sp sig 64

end BtcLean.Impl.ISA.RV64.XOnly
