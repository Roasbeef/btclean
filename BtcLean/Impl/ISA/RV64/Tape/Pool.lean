import BtcLean.Impl.ISA.Tape.Content
import BtcLean.Impl.ISA.Reflect.Shape

/-!
  # Constant tables

  A table lies at a linked address, or at an address that the loader has chosen. Its words are
  numbers, or values that the loader has chosen.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (Shape)
open BtcLean.Impl.ISA.Tape

/-- A constant table. The bases from 35 on stand for the values of the loader. -/
structure Pool where
  /-- The base of the address. -/
  base : Nat
  /-- The offset of the address. -/
  offset : Nat
  /-- The words. -/
  row : List Content
  deriving Repr, Inhabited, Lean.ToExpr

/-- The value of a base. -/
def look (g : Nat → Word) (b : Nat) : Word := match b with
  | 0 => 0
  | b + 1 => g (b - 34)

/-- The value of a word in a table. -/
def worth (g : Nat → Word) : Content → Word
  | .addr b off => look g b + BitVec.ofNat 64 off
  | _ => 0

/-- The number belongs to no register. -/
def distant (b : Nat) : Bool := b.beq 0 || Nat.ble 35 b

/-- A word that no register describes. -/
def constant : Content → Bool
  | .addr b _ => distant b
  | _ => false

namespace Pool

/-- The memory range of a table. -/
def shape (e : Pool) : Shape := ⟨e.base, e.offset, 8 * e.row.length, 8, false⟩

/-- The address. -/
def address (g : Nat → Word) (e : Pool) : Word := look g e.base + BitVec.ofNat 64 e.offset

/-- No register describes the table. -/
def fine (e : Pool) : Bool := distant e.base && e.row.all constant

end Pool

end BtcLean.Impl.ISA.RV64.Tape
