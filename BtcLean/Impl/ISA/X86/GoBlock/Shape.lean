import BtcLean.Impl.ISA.Reflect.Named
import BtcLean.Impl.ISA.X86.Reflect.Snapshot

/-!
  # The rounds of btcd's block functions on x86-64

  The block functions of SHA-1 and SHA-256 have a loop over the blocks. One
  pass starts with the chaining words in registers. It reads the block, keeps
  the last words of the schedule in the frame and ends in front of the final
  sums. The rounds are loops with a counter, so the kernel follows them.
-/

namespace BtcLean.Impl.ISA.X86.GoBlock

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect

/-- The place of a word in a list of registers. -/
def place (i : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | j :: rest, k => match i.beq j with
    | true => some k
    | false => place i rest (k + 1)

/-- The registers before the rounds. Each chaining word is in the low half of its register.
RBX points to the block, which is base 3, and RSP to the frame, which is base 2. The other
registers have their own values. -/
def startReg (words : List Nat) (i : Nat) : Cell := match i with
  | 3 => .whole (.addr 3 0)
  | 4 => .whole (.addr 2 0)
  | i => match place i words 1 with
    | some k => .whole (.word .loose (.name k))
    | none => .whole (.addr (100 + i) 0)

/-- The memory of one pass: the frame, the block and the tables of constants. -/
def passShapes (frame : Nat) (tables : List Shape) : List Shape :=
  ⟨2, 0, frame, 1, true⟩ :: ⟨3, 0, 64, 1, false⟩ :: tables

/-- The state before the rounds. The first names are the chaining words, and the next 16
names are the words of the block. -/
def passStart (pc frame : Nat) (words : List Nat) (tables : List (List Cell)) : Snapshot where
  pc := pc
  regs := (List.range 49).map (startReg words)
  flags := .none
  cells := List.replicate (frame / 8) (.whole .top) :: pairs .reversed (words.length + 1) 8 ::
    tables

end BtcLean.Impl.ISA.X86.GoBlock
