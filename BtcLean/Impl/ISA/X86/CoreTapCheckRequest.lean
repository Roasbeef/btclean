import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.X86.CoreTapCheckSites
import BtcLean.Impl.ISA.X86.CoreTapTweakSites
import BtcLean.Impl.ISA.X86.XOnlyGlobals

/-!
  # Calls to x86-64 XOnlyPubKey::CheckTapTweak

  The method belongs to the output key. Its arguments are the internal key,
  the merkle root and the parity of the output key. The stack block includes
  the frame of ComputeTapTweakHash and the stack that libsecp256k1 uses.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher (Texts user)
open StackBlock (Foreign)

/-- The stack block of the function and of all calls. -/
abbrev block : Word × Nat := XOnly.zone 168

/-- The linked code outside libsecp256k1. -/
abbrev codes : List (Word × Array (BitVec 8)) :=
  [(here, EvalImages.coreAMD64XOnlyCheckTapTweak),
    (CoreTapTweak.here, CoreTapTweak.routine.code)]

/-- A call for the output key at `out`. The return link is at `sp + 168`. -/
structure Request (p : Permissions) (sp : Word) (s : State) (out key root : Word)
    (odd : Bool) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 168#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped. -/
  texts : Texts codes p s.mem
  /-- The stack of the method and its calls. -/
  room : XOnly.Room p sp 168 8
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : XOnly.Globals p block sp s.fsBase s.mem
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 168#64) 8).toNat < 2 ^ 47
  /-- RDI is the output key. -/
  outArg : s.regs 7 = out
  /-- RSI is the internal key. -/
  keyArg : s.regs 6 = key
  /-- RDX is the merkle root. -/
  rootArg : s.regs 2 = root
  /-- The call has a root. -/
  some : root ≠ 0
  /-- CL is the parity of the output key. -/
  parityArg : (s.regs 1).truncate 8 = if odd then (1 : BitVec 8) else 0
  /-- The output key is a caller range. -/
  outArea : Foreign (user p) block sp out 32
  /-- So is the internal key. -/
  keyArea : Foreign (user p) block sp key 32
  /-- So is the merkle root. -/
  rootArea : Foreign (user p) block sp root 32
  /-- The global context for the TapTweak tag is a caller range. -/
  tagArea : Foreign (user p) block sp CoreTapTweak.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem CoreTapTweak.tagged (tagPrefix "TapTweak")

end BtcLean.Impl.ISA.X86.CoreTapCheck
