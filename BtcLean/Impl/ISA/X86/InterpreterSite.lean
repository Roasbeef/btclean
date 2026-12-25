import BtcLean.Impl.ISA.X86.InterpreterStage

/-!
  # The registers of EvalScript between two steps on x86-64

  RBP addresses the frame and R12 the script object. No other register
  carries a value from one opcode to the next.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The linked entry of EvalScript. -/
abbrev evalEntry : Word := coreAMD64EvalScriptBase

/-- The body of EvalScript is at the instruction `pc`. -/
structure EvalSite (fs : Word) (E : EvalCall) (pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The stack pointer. -/
  top : v.regs 4 = E.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = E.sp + 1840#64
  /-- The script object. -/
  script : v.regs 12 = E.script
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false

variable {fs pc : Word} {E : EvalCall} {g : Nat → Word} {v : State}

/-- A callee returns to the body. -/
theorem EvalSite.back (site : CallSite E.sp fs g pc v) (frame : g 5 = E.sp + 1840#64)
    (script : g 12 = E.script) : EvalSite fs E pc v :=
  ⟨site.pc, site.top, (site.kept 5 (by simp [calleeSaved])).trans frame,
    (site.kept 12 (by simp [calleeSaved])).trans script, site.tls, site.direction⟩

/-- The steps of the code start at the site. -/
theorem EvalSite.arrives {p : Permissions} {P : State → Prop} (site : EvalSite fs E pc v)
    (run : CheckedArrives p ⟨pc, v.regs, v.flags, v.mem, fs⟩ P) : CheckedArrives p v P := by
  obtain ⟨pc', r, f, m, fs'⟩ := v
  obtain ⟨rfl, -, -, -, rfl, -⟩ := site
  exact run

end BtcLean.Impl.ISA.X86.Interpreter
