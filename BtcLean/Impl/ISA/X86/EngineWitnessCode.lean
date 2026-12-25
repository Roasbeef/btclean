import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.EngineWitnessAccess

/-!
  # The functions that btcd's NewEngine calls under the witness rule on x86-64

  With an active witness rule, NewEngine looks for a witness program in the
  locking script and in the redeem script of a P2SH input. For a program it also
  looks up the spent output.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages

/-- The code of these functions is loaded and stays live. -/
structure WitnessCode (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word) : Prop where
  /-- The function that stores the program in the engine. -/
  build : Loaded live sp m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
  /-- The test for a witness program. -/
  test : Loaded live sp m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
    (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
  /-- The function that takes a witness program apart. -/
  split : Loaded live sp m btcdAMD64ExtractWitnessProgramInfoBase btcdAMD64ExtractWitnessProgramInfo
    (UserSpan p.executable btcdAMD64ExtractWitnessProgramInfoBase
      btcdAMD64ExtractWitnessProgramInfo.size)
  /-- The function that finds the redeem script. -/
  last : Loaded live sp m btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData
    (UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
  /-- The lookup of the spent output. -/
  fetch : Loaded live sp m btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut
    (UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)

end BtcLean.Impl.ISA.X86.NewEngine
