import BtcLean.Impl.ISA.RV64.CoreExecutePieces
import BtcLean.Impl.ISA.RV64.CoreFrameState
import BtcLean.Impl.ISA.RV64.CoreScriptHashSite

/-!
  # The parameters of one ExecuteWitnessScript call on RV64

  Everything that stays the same during a call is collected here: the frame,
  the arguments and the words that the caller expects back. The offsets are
  relative to the stack pointer of the body.

  Checked claims:
  * The local variables are apart from the stack below the frame.
  * The registers of the body are kept by every callee.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State put put_apply)
open CoreEval (Regs)
open CoreScriptHash (VerifySite keepRegs joinRegs headRegs)
open CoreSha (saved)
open CoreSpend hiding Linked

/-- The parameters of one call of ExecuteWitnessScript. -/
structure ExecuteCall where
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
  /-- The script object. -/
  script : Word
  /-- The script bytes. -/
  data : Word
  /-- The contents of the script. -/
  code : List UInt8
  /-- The verification flags. -/
  flags : Word
  /-- The signature version. -/
  version : Word
  /-- The signature checker. -/
  checker : Word
  /-- The execution data. -/
  exec : Word
  /-- The bytes of the execution data that the call may change. EvalScript
  changes 40 of them, and 121 in a tapscript, where it charges the budget. -/
  execSize : Nat
  /-- The status word. -/
  err : Word

/-- The stack that a call uses. EvalScript and its callees need most of it. -/
def executeShape : FrameShape := ⟨67520, 176⟩

/-- The shape has room for storage calls. -/
theorem executeShape_calls : executeShape.Fits callSlots := by decide

/-- The local variables that never change. -/
def ExecuteCall.cells (C : ExecuteCall) : List (Word × Nat × Word) :=
  [(0#64, 8, C.checker), (8#64, 8, C.exec), (56#64, 8, C.guard), (72#64, 8, C.g 27),
    (80#64, 8, C.g 26), (88#64, 8, C.g 25), (96#64, 8, C.g 24), (104#64, 8, C.g 23),
    (112#64, 8, C.g 22), (120#64, 8, C.g 21), (128#64, 8, C.g 20), (136#64, 8, C.g 19),
    (144#64, 8, C.g 18), (152#64, 8, C.g 9), (160#64, 8, C.g 8), (168#64, 8, C.back)]

/-- What the function may change for its caller: the status and the
execution data. -/
def ExecuteCall.rest (C : ExecuteCall) : List (Word × Nat) :=
  [(C.err, 4), (C.exec, C.execSize)]

/-- The registers that hold their values up to the epilogue. -/
def ExecuteCall.live (C : ExecuteCall) : List (Nat × Word) :=
  [(2, C.sp), (3, C.g 3), (4, C.g 4), (27, C.cell)]

/-- The registers of the body: the script, the flags, the version and the
status pointer. -/
def ExecuteCall.main (C : ExecuteCall) : List (Nat × Word) :=
  C.live ++ [(19, C.script), (24, C.flags), (22, C.version), (21, C.err)]

/-- The registers in the copy loop: the old item, the new header, the end of
the old items and a constant. -/
def ExecuteCall.copying (C : ExecuteCall) (src dst stop : Word) : List (Nat × Word) :=
  C.main ++ [(9, src), (8, dst), (20, stop), (23, 1)]

/-- The registers after the copy: the start and the end of the elements. -/
def ExecuteCall.holding (C : ExecuteCall) (out stop : Word) : List (Nat × Word) :=
  C.main ++ [(9, out), (8, stop)]

/-- The registers during the release: the result, the present element and
the end of the elements. -/
def ExecuteCall.freeing (C : ExecuteCall) (value cur stop : Word) : List (Nat × Word) :=
  C.live ++ [(18, value), (9, cur), (8, stop)]

variable {C : ExecuteCall} {r g : Nat → Word} {src dst stop out value cur pc sp : Word}
  {vals : List (Nat × Word)} {u : State} {vars : List (Word × Nat × Word)}

/-- The registers of the body one by one. -/
theorem executeRegs (h : Regs C.main r) : r 2 = C.sp ∧ r 3 = C.g 3 ∧ r 4 = C.g 4 ∧
    r 27 = C.cell ∧ r 19 = C.script ∧ r 24 = C.flags ∧ r 22 = C.version ∧ r 21 = C.err := by
  simpa [Regs, ExecuteCall.main, ExecuteCall.live] using h

/-- The registers in the copy loop. -/
theorem copyingRegs (h : Regs (C.copying src dst stop) r) :
    r 2 = C.sp ∧ r 9 = src ∧ r 8 = dst ∧ r 20 = stop ∧ r 23 = 1 :=
  ⟨(executeRegs (headRegs h)).1, h (9, src) (by simp [ExecuteCall.copying]),
    h (8, dst) (by simp [ExecuteCall.copying]), h (20, stop) (by simp [ExecuteCall.copying]),
    h (23, 1) (by simp [ExecuteCall.copying])⟩

/-- The registers after the copy. -/
theorem holdingRegs (h : Regs (C.holding out stop) r) : r 2 = C.sp ∧ r 9 = out ∧ r 8 = stop :=
  ⟨(executeRegs (headRegs h)).1, h (9, out) (by simp [ExecuteCall.holding]),
    h (8, stop) (by simp [ExecuteCall.holding])⟩

/-- The registers during the release. -/
theorem freeingRegs (h : Regs (C.freeing value cur stop) r) : r 2 = C.sp ∧ r 3 = C.g 3 ∧
    r 4 = C.g 4 ∧ r 27 = C.cell ∧ r 18 = value ∧ r 9 = cur ∧ r 8 = stop := by
  simpa [Regs, ExecuteCall.freeing, ExecuteCall.live] using h

/-- Show that a step keeps the listed registers. -/
macro (name := ewsKept) "ews_kept" : tactic => `(tactic| simp [ExecuteCall.main, ExecuteCall.live,
  ExecuteCall.copying, ExecuteCall.holding, ExecuteCall.freeing, Btcd.RiscV.put_apply])

/-- A callee keeps the listed values. -/
theorem returnRegs (h : Regs vals g) (site : CallSite sp g pc u)
    (own : ∀ v ∈ vals, v.1 ∈ saved ∨ v = (2, sp)) : Regs vals u.regs := by
  intro v mem
  rcases own v mem with in_ | rfl
  · exact (site.kept _ in_).trans (h v mem)
  · exact site.top

/-- The registers of the copy loop are kept by every callee. -/
theorem copyingOwn : ∀ v ∈ C.copying src dst stop, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ExecuteCall.copying, ExecuteCall.main, ExecuteCall.live, saved]

/-- So are those of the body. -/
theorem executeOwn : ∀ v ∈ C.main, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ExecuteCall.main, ExecuteCall.live, saved]

/-- So are those of the release. -/
theorem freeingOwn : ∀ v ∈ C.freeing value cur stop, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ExecuteCall.freeing, ExecuteCall.live, saved]

/-- The registers do not depend on register 15. -/
theorem copyingPut (h : Regs (C.copying src dst stop) r) (q : Word) :
    Regs (C.copying src dst stop) (put r 15 q) := keepRegs h (by ews_kept)

/-- The variables that never change are above the stack of the storage
calls. -/
theorem execute_clear : Clearance executeShape C.cells := by
  simp only [Clearance, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- So are the header of the script stack and these variables. -/
theorem open_clear {a b c : Word} : Clearance executeShape
    ((32#64, 8, a) :: (40#64, 8, b) :: (48#64, 8, c) :: C.cells) := by
  simp only [Clearance, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

end BtcLean.Impl.ISA.RV64.CoreWitness
