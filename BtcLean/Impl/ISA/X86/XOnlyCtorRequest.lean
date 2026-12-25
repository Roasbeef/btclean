import BtcLean.Impl.ISA.X86.XOnlyCall
import BtcLean.Impl.ISA.X86.XOnlyGlobals

/-!
  # A call of the x86-64 XOnlyPubKey constructor

  The caller passes the object and a span of 32 bytes. The object may
  lie anywhere outside the stack of the constructor.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher (user)
open StackBlock (Away Foreign)

/-- The linked address of the constructor. -/
abbrev ctorBase : Word := coreAMD64XOnlyPubKeyCtorBase

/-- The constructor is mapped and executable. -/
abbrev CtorText (p : Permissions) (m : Memory) : Prop :=
  Mapped ctorBase coreAMD64XOnlyPubKeyCtor m ∧
    UserSpan p.executable ctorBase coreAMD64XOnlyPubKeyCtor.size

/-- The stack block of the constructor and of memmove. -/
abbrev ctorZone : Word × Nat := zone 24

/-- A call of the constructor. The return link is at `sp + 24`. -/
structure CtorRequest (p : Permissions) (sp : Word) (s : State) (obj src : Word) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = ctorBase
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 24#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code of the constructor is mapped. -/
  text : CtorText p s.mem
  /-- The stack of the constructor and of memmove. -/
  room : Room p sp 24 8
  /-- The code of memmove and the stack guard. -/
  globals : Globals p ctorZone sp s.fsBase s.mem
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 24#64) 8).toNat < 2 ^ 47
  /-- RDI is the object. -/
  objArg : s.regs 7 = obj
  /-- RSI is the source. -/
  srcArg : s.regs 6 = src
  /-- RDX is the length. -/
  lenArg : s.regs 2 = 32
  /-- The object is writable. -/
  write : UserSpan p.writable obj 32
  /-- It lies outside the stack block and the link. -/
  area : Away (zone 32) sp obj 32
  /-- The source is a caller range. -/
  source : Foreign (user p) (zone 32) sp src 32
  /-- It is apart from the object. -/
  apart : DisjointRead obj 32 src 32
  /-- The object is apart from the stack guard. -/
  guard : DisjointRead obj 32 (s.fsBase + 40#64) 8
  /-- It is apart from the data of libsecp256k1. -/
  avoid : Avoids [(obj, 32)]

end BtcLean.Impl.ISA.X86.XOnly
