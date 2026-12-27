import BtcLean.Impl.ISA.RV64.WideMachine

/-!
  # The instructions of the wide RV64 machine

  An instruction is one of the first machine or one of the added ones.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word State Instruction)

/-- An instruction of the wide machine. -/
inductive Op where
  /-- An instruction of the first machine. -/
  | base (op : Instruction)
  /-- One of the added instructions. -/
  | more (op : Extra)
  deriving Lean.ToExpr

/-- The effect of an instruction of `width` bytes. -/
def Op.execute (width : Nat) (s : State) : Op → State
  | .base op => Btcd.RiscV.execute op width s
  | .more op => Wide.execute op width s

/-- The memory permissions of an instruction. -/
def Op.Allowed (p : Permissions) (regs : Nat → Word) : Op → Prop
  | .base op => RV64.Allowed p regs op
  | .more op => Wide.Allowed p regs op

end BtcLean.Impl.ISA.RV64.Wide
