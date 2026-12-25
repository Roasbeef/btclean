import BtcLean.Impl.ISA.RV64.XOnlyClears
import BtcLean.Impl.ISA.RV64.XOnlyCtorFrame
import BtcLean.Impl.ISA.RV64.XOnlyGlobals

/-!
  # A call of the RV64 XOnlyPubKey constructor

  The caller passes the object and a span of 32 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word State)
open Hasher (Env)
open StackBlock (Foreign Within)

/-- A call of the constructor. The stack pointer at entry is `sp + 80`. The
block of `n` bytes above `sp` includes the frame of the caller. -/
structure CtorRequest (p : Permissions) (sp cell : Word) (n : Nat) (s : State) (o src : Word) :
    Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = ctorBase
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 80#64
  /-- The code of the constructor is mapped. -/
  env : Env ctorRoutine p sp s.mem
  /-- The stack of the constructor, its calls and its caller. -/
  room : Room p sp n
  /-- The linked data. -/
  globals : Globals p (zone n) sp cell s.mem
  /-- RA is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- A0 is the object. -/
  objArg : s.regs 10 = sp + o
  /-- A1 is the span. -/
  srcArg : s.regs 11 = src
  /-- A2 is its length. -/
  lenArg : s.regs 12 = 32
  /-- The object is in the block. -/
  inside : Within (zone n) (ctorWrites o)
  /-- It lies above the frame of the constructor. -/
  apart : Clears o
  /-- The span is a caller range. -/
  source : Foreign p.readable (zone n) sp src 32

end BtcLean.Impl.ISA.RV64.XOnly
