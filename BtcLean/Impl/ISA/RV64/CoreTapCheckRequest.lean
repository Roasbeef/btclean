import BtcLean.Impl.ISA.RV64.CoreTapCheckFrame
import BtcLean.Impl.ISA.RV64.CoreTapTweakMain
import BtcLean.Impl.ISA.RV64.HasherRoom
import BtcLean.Impl.ISA.RV64.XOnlyCall
import BtcLean.Impl.ISA.RV64.XOnlyGlobals

/-!
  # Calls to RV64 XOnlyPubKey::CheckTapTweak

  The method belongs to the output key. Its arguments are the internal key,
  the merkle root and the parity of the output key. The stack block includes
  the frame of ComputeTapTweakHash and the stack that libsecp256k1 uses.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word State)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher (Room Texts)
open StackBlock (Foreign)

/-- The stack block of the function and of all calls. -/
abbrev block : Word × Nat := XOnly.zone 192

/-- The linked code outside libsecp256k1. -/
abbrev codes : List (Word × Array (BitVec 8)) :=
  [(here, routine.code), (CoreTapTweak.here, CoreTapTweak.routine.code)]

/-- A call for the output key at `out`. The stack pointer at entry is
`sp + 192`. -/
structure Request (p : Permissions) (sp cell : Word) (s : State) (out key root : Word)
    (odd : Bool) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 192#64
  /-- The code is mapped. -/
  texts : Texts codes p s.mem
  /-- The stack block may be used. -/
  room : Room p block sp
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : XOnly.Globals p block sp cell s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the output key. -/
  outArg : s.regs 10 = out
  /-- A1 is the internal key. -/
  keyArg : s.regs 11 = key
  /-- A2 is the merkle root. -/
  rootArg : s.regs 12 = root
  /-- The call has a root. -/
  some : root ≠ 0
  /-- A3 is the parity of the output key. -/
  parityArg : s.regs 13 = if odd then 1 else 0
  /-- The output key is a caller range. -/
  outArea : Foreign p.readable block sp out 32
  /-- So is the internal key. -/
  keyArea : Foreign p.readable block sp key 32
  /-- So is the merkle root. -/
  rootArea : Foreign p.readable block sp root 32
  /-- The global context for the TapTweak tag is a caller range. -/
  tagArea : Foreign p.readable block sp CoreTapTweak.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem CoreTapTweak.tagged (tagPrefix "TapTweak")

end BtcLean.Impl.ISA.RV64.CoreTapCheck
