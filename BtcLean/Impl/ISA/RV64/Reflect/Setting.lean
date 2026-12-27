import BtcLean.Impl.ISA.RV64.Reflect.Run

/-!
  # The fixed data of checked stretches

  A function runs in stretches. The kernel checks each one by computation.
  The generator of the descriptions does not have to be trusted.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Instruction reg)
open BtcLean.Impl.ISA.Reflect

/-- The fixed data of a run. -/
structure Setting where
  /-- The named words. -/
  table : Table
  /-- The memory ranges. -/
  shapes : List Shape
  /-- The machine code. -/
  code : CodeNumeral
  /-- The address of the library function that reverses the bytes of a word. -/
  entry : Nat

namespace Setting

/-- Run a number of instructions and compare the result. -/
def check (G : Setting) (n : Nat) (s s' : Snapshot) : Bool :=
  match run G.table G.shapes G.code G.entry n s with
  | .ok r => r.fits s'
  | _ => false

/-- The condition of a branch. -/
def condition (r : Nat → Word) : Instruction → Option Bool
  | .beq a b _ => some (reg r a == reg r b)
  | .bne a b _ => some (reg r a != reg r b)
  | .bltu a b _ => some (decide ((reg r a).toNat < (reg r b).toNat))
  | .bgeu a b _ => some (decide ((reg r b).toNat ≤ (reg r a).toNat))
  | _ => none

/-- The distance of the target of a branch. -/
def distance : Instruction → Nat
  | .beq _ _ v | .bne _ _ v | .bltu _ _ v | .bgeu _ _ v => v.toNat
  | _ => 0

/-- The address after a branch. -/
def target (G : Setting) (pc : Nat) (taken : Bool) : Nat := match G.code.fetch pc with
  | some (op, width) => match taken with
    | true => (pc + distance op) % 0x10000000000000000
    | false => pc + width
  | none => pc

end Setting

end BtcLean.Impl.ISA.RV64.Reflect
