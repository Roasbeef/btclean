import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # The parameters of one VerifyWitnessProgram call on x86-64

  Everything that stays the same during a call is collected here. The
  offsets are relative to the stack pointer of the body.

  Checked claims:
  * The frame has room for ExecuteWitnessScript and for storage calls.
  * The local variables are apart from the stack below the frame.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word)
open StackBlock (spots)

/-- The parameters of one call of VerifyWitnessProgram. -/
structure ProgramCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
  /-- The stack guard. -/
  guard : Word
  /-- The vector that holds the program. -/
  program : Word
  /-- The bytes of the program. -/
  data : Word
  /-- The contents of the program. -/
  hash : List UInt8
  /-- The verification flags. -/
  flags : Word
  /-- The signature checker. -/
  checker : Word
  /-- The status word. -/
  err : Word

/-- The stack that a call uses. ExecuteWitnessScript needs most of it. -/
def programShape : FrameShape := ⟨67808, 744⟩

/-- The shape has room for storage calls. -/
theorem programShape_usable : programShape.Usable := ⟨by decide, by decide⟩

/-- The local variables that never change. -/
def ProgramCall.cells (C : ProgramCall) : List (Word × Nat × Word) :=
  [(40#64, 8, C.checker), (52#64, 4, C.flags), (664#64, 8, C.guard), (680#64, 8, C.g 3),
    (688#64, 8, C.g 12), (696#64, 8, C.g 13), (704#64, 8, C.g 14), (712#64, 8, C.g 15),
    (720#64, 8, C.g 5), (728#64, 8, C.back)]

/-- The variables before the result is known. The slot of the program holds
the result later. -/
def ProgramCall.building (C : ProgramCall) : List (Word × Nat × Word) :=
  (56#64, 8, C.program) :: C.cells

/-- What the function may change for its caller: the status. -/
def ProgramCall.rest (C : ProgramCall) : List (Word × Nat) := [(C.err, 4)]

/-- The variables are above the stack of the storage calls. -/
theorem building_clear {C : ProgramCall} : Clearance programShape C.building := by
  simp only [Clearance, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

end BtcLean.Impl.ISA.X86.Witness
