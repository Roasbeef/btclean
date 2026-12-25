import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.WitnessScriptEnter

/-!
  # The parameters of one ExecuteWitnessScript call on x86-64

  Everything that stays the same during a call is collected here: the frame,
  the arguments and the words that the caller expects back. The offsets are
  relative to the stack pointer of the body.

  Checked claims:
  * The frame has room for the storage calls.
  * The local variables are apart from the stack below the frame.
  * The place of the next header changes without the other variables.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The parameters of one call of ExecuteWitnessScript. -/
structure ExecuteCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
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
  /-- The signature version: 1 for version 0 witness scripts and 3 for tapscripts. -/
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
def executeShape : FrameShape := ⟨67632, 176⟩

/-- The shape has room for storage calls. -/
theorem executeShape_usable : executeShape.Usable := ⟨by decide, by decide⟩

/-- The local variables that never change. -/
def ExecuteCall.cells (C : ExecuteCall) : List (Word × Nat × Word) :=
  [(0#64, 8, C.exec), (8#64, 8, C.checker), (24#64, 8, C.err), (32#64, 4, C.flags),
    (36#64, 4, C.version), (88#64, 8, C.guard), (104#64, 8, C.g 3), (112#64, 8, C.g 12),
    (120#64, 8, C.g 13), (128#64, 8, C.g 14), (136#64, 8, C.g 15), (144#64, 8, C.g 5),
    (152#64, 8, C.back)]

/-- What the function may change for its caller: the status and the
execution data. -/
def ExecuteCall.rest (C : ExecuteCall) : List (Word × Nat) :=
  [(C.err, 4), (C.exec, C.execSize)]

/-- The registers of the body. RBX has the present item, R14 the script and
R15 the end of the items. -/
structure RowSite (C : ExecuteCall) (fs cur stop pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The stack pointer. -/
  top : v.regs 4 = C.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = C.sp + 144#64
  /-- The present item. -/
  item : v.regs 3 = cur
  /-- The script. -/
  script : v.regs 14 = C.script
  /-- The end of the items. -/
  stop : v.regs 15 = stop

variable {C : ExecuteCall} {a b : Word}

/-- The variables during the copy: the new outer block and the place of the
next header are known as well. -/
def ExecuteCall.copying (C : ExecuteCall) (new dst : Word) (n : Nat) :
    List (Word × Nat × Word) :=
  (40#64, 8, dst) :: (16#64, 8, new) :: (64#64, 8, new) :: (80#64, 8, new + word (24 * n)) ::
    C.cells

/-- They are above the stack of the storage calls. -/
theorem copying_clear {n : Nat} : Clearance executeShape (C.copying a b n) := by
  simp only [Clearance, ExecuteCall.copying, ExecuteCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- So are the variables that never change. -/
theorem cells_clear : Clearance executeShape C.cells := fun z mem =>
  copying_clear (C := C) (a := 0) (b := 0) (n := 0) z (by
    simp only [ExecuteCall.copying, cellSlots, List.map_cons, List.mem_cons]
    exact .inr (.inr (.inr (.inr mem))))

/-- The place of the next header may be stored. -/
theorem copying_next {m : Memory} {dst dst' : Word} {n : Nat}
    (cells : Cells m C.sp (C.copying a dst n)) :
    Cells (storeLE 8 m (C.sp + 40#64) dst') C.sp (C.copying a dst' n) := by
  have tail : Cells m C.sp (C.copying a dst n).tail := fun v mem =>
    cells v (List.mem_of_mem_tail mem)
  have keep : Changes (spots C.sp [(40#64, 8)]) m (storeLE 8 m (C.sp + 40#64) dst') := by
    simpa [spots] using storeLE_changes
  refine List.forall_mem_cons.mpr ⟨StackReads.eight .., tail.changes keep (spots_apart ?_)⟩
  simp only [ExecuteCall.copying, ExecuteCall.cells, cellSlots, List.tail_cons, List.map_cons,
    List.map_nil]
  decide

end BtcLean.Impl.ISA.X86.Witness
