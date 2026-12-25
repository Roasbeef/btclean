import BtcLean.Impl.ISA.RV64.CoreExecuteCall
import BtcLean.Impl.ISA.RV64.CoreProgramPieces

/-!
  # The parameters of one VerifyWitnessProgram call on RV64

  Everything that stays the same during a call is collected here. The
  offsets are relative to the stack pointer of the body.

  Checked claims:
  * The frame has room for ExecuteWitnessScript and for storage calls.
  * The local variables are apart from the stack below the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word State put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (headRegs)
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots)

/-- The parameters of one call of VerifyWitnessProgram. -/
structure ProgramCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
  /-- The place of the stack guard. -/
  cell : Word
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
def programShape : FrameShape := ⟨67696, 800⟩

/-- The shape has room for storage calls. -/
theorem programShape_calls : programShape.Fits callSlots := by decide

/-- The local variables that never change. -/
def ProgramCall.cells (C : ProgramCall) : List (Word × Nat × Word) :=
  [(8#64, 8, C.checker), (680#64, 8, C.guard), (696#64, 8, C.g 27), (704#64, 8, C.g 26),
    (712#64, 8, C.g 25), (720#64, 8, C.g 24), (728#64, 8, C.g 23), (736#64, 8, C.g 22),
    (744#64, 8, C.g 21), (752#64, 8, C.g 20), (760#64, 8, C.g 19), (768#64, 8, C.g 18),
    (776#64, 8, C.g 9), (784#64, 8, C.g 8), (792#64, 8, C.back)]

/-- What the function may change for its caller: the status. -/
def ProgramCall.rest (C : ProgramCall) : List (Word × Nat) := [(C.err, 4)]

/-- The registers that hold their values up to the epilogue. -/
def ProgramCall.live (C : ProgramCall) : List (Nat × Word) :=
  [(2, C.sp), (3, C.g 3), (4, C.g 4), (21, C.cell)]

/-- The registers that every path keeps: the flags, the status pointer, the
witness items and the program. -/
def ProgramCall.ground (C : ProgramCall) (src : Word) : List (Nat × Word) :=
  C.live ++ [(8, C.flags), (18, C.err), (22, src), (26, C.program)]

/-- The registers of the body. S3 counts the `n` witness items and S4 has
the size of their headers. -/
def ProgramCall.main (C : ProgramCall) (src : Word) (n : Nat) : List (Nat × Word) :=
  C.ground src ++ [(19, word n), (20, word (24 * n))]

/-- The registers while the script for a key hash is built. S3 is the
script. -/
def ProgramCall.making (C : ProgramCall) (src : Word) : List (Nat × Word) :=
  C.ground src ++ [(19, C.sp + 152#64)]

/-- The registers at the exit. S7 is the result. -/
def ProgramCall.leaving (C : ProgramCall) (value : Word) : List (Nat × Word) :=
  C.live ++ [(23, value)]

variable {C : ProgramCall} {r : Nat → Word} {src value : Word} {n : Nat}

/-- The registers of every path one by one. -/
theorem groundRegs (h : Regs (C.ground src) r) : r 2 = C.sp ∧ r 3 = C.g 3 ∧ r 4 = C.g 4 ∧
    r 21 = C.cell ∧ r 8 = C.flags ∧ r 18 = C.err ∧ r 22 = src ∧ r 26 = C.program := by
  simpa [Regs, ProgramCall.ground, ProgramCall.live] using h

/-- The two sizes in the registers of the body. -/
theorem mainSizes (h : Regs (C.main src n) r) : r 19 = word n ∧ r 20 = word (24 * n) :=
  ⟨h (19, word n) (by simp [ProgramCall.main]),
    h (20, word (24 * n)) (by simp [ProgramCall.main])⟩

/-- The register of the script. -/
theorem makingRegs (h : Regs (C.making src) r) : r 19 = C.sp + 152#64 :=
  h (19, _) (by simp [ProgramCall.making])

/-- The registers at the exit one by one. -/
theorem leavingRegs (h : Regs (C.leaving value) r) : r 2 = C.sp ∧ r 3 = C.g 3 ∧ r 4 = C.g 4 ∧
    r 21 = C.cell ∧ r 23 = value := by
  simpa [Regs, ProgramCall.leaving, ProgramCall.live] using h

/-- Show that a step keeps the listed registers. -/
macro (name := vwpKept) "vwp_kept" : tactic => `(tactic| simp [ProgramCall.main, ProgramCall.live,
  ProgramCall.ground, ProgramCall.making, ProgramCall.leaving, Btcd.RiscV.put_apply])

/-- Every callee keeps the registers of the body. -/
theorem mainOwn : ∀ v ∈ C.main src n, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.main, ProgramCall.ground, ProgramCall.live, saved]

/-- The same while the script is built. -/
theorem makingOwn : ∀ v ∈ C.making src, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.making, ProgramCall.ground, ProgramCall.live, saved]

/-- So it does with those of the exit. -/
theorem leavingOwn : ∀ v ∈ C.leaving value, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.leaving, ProgramCall.live, saved]

/-- The variables are above the stack of the storage calls. -/
theorem program_clear : Clearance programShape C.cells := by
  simp only [Clearance, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

end BtcLean.Impl.ISA.RV64.CoreWitness
