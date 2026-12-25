import BtcLean.Impl.ISA.X86.InterpreterSite

/-!
  # The registers of the interpreter loop on x86-64

  Checked claims:
  * `Site.eval`: these registers and a clear direction flag are what the
    proofs of the interpreter loop ask for.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- The registers of the body at the instruction with this offset. -/
structure Site (fs sp script : Word) (pc : Nat) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = evalEntry + BitVec.ofNat 64 pc
  /-- The stack pointer. -/
  top : t.regs 4 = sp
  /-- The frame pointer. -/
  frame : t.regs 5 = sp + 1840#64
  /-- The script object. -/
  script : t.regs 12 = script
  /-- The thread base. -/
  tls : t.fsBase = fs

variable {fs : Word} {E : EvalCall} {pc : Nat} {t : State}

/-- The registers together with the direction flag. -/
theorem Site.eval (h : Site fs E.sp E.script pc t) (df : t.directionFlag = false) :
    EvalSite fs E (evalEntry + BitVec.ofNat 64 pc) t :=
  ⟨h.pc, h.top, h.frame, h.script, h.tls, df⟩

end BtcLean.Impl.ISA.X86.Interpreter
