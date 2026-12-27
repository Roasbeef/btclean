import BtcLean.Impl.ISA.X86.GoBlock.Shape
import BtcLean.Impl.ISA.X86.Reflect.Command
import BtcLean.Impl.ISA.X86.Reflect.Return

/-!
  # What the kernel checks about one pass

  A checked run has the recorded state in front of the final sums and the
  comparisons of that state. Everything else about the pass follows from these
  facts.
-/

namespace BtcLean.Impl.ISA.X86.GoBlock

open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect

/-- The place of an old chaining word during the rounds. -/
inductive OldPlace where
  /-- The low half of a register. -/
  | reg (i : Nat)
  /-- Four bytes of the frame. -/
  | slot (offset : Nat)

/-- The recorded state has the named word there. -/
def OldPlace.has (s : Snapshot) (k : Nat) : OldPlace → Bool
  | .reg i => (s.reg i).fits (.whole (.word .loose (.name k)))
  | .slot o => ((nth Cells.unknown (o / 8) (nth [] 0 s.cells)).half (Nat.ble 4 (o % 8))).fits
      (.some (.name k))

/-- The word in the low half of a register, plus an old chaining word, is the new one. -/
def sumsTo (t : Table) (s : Snapshot) (words : List Nat) (news : List Expr) (k : Nat) : Bool :=
  match (s.val (nth 0 k words)).expr.bind (t.add (.name (k + 1))) with
  | .ok e => e.beq (nth (.const 0) k news)
  | _ => false

/-- The registers that a pass keeps: the pointer and the lengths of the message, the stack
pointer, the frame pointer, the goroutine, the zero vector and the direction flag. -/
def keptRegs : List Nat := [1, 3, 4, 5, 7, 14, 46, 47, 48]

/-- A checked run of the rounds of one block. -/
structure PassRun where
  /-- The linked code. -/
  code : CodeNumeral
  /-- The named words. -/
  table : Table
  /-- The address of the first instruction. -/
  entry : Nat
  /-- The size of the frame. -/
  frame : Nat
  /-- The registers of the chaining words. -/
  words : List Nat
  /-- The places of the old chaining words. -/
  olds : List OldPlace
  /-- The tables of constants. -/
  tables : List Shape
  /-- The contents of the tables. -/
  rows : List (List Cell)
  /-- The state in front of the sums. -/
  last : Snapshot
  /-- The new chaining words. -/
  news : List Expr
  /-- The mask of the table covers all lanes. -/
  ready : table.Ready
  /-- The names of the start are free. -/
  opens : table.opens (words.length + 16) = true
  /-- There is room for more names. -/
  room : words.length + 16 < capacity
  /-- The frame is a list of cells. -/
  whole : frame % 8 = 0
  /-- The checked stretch. -/
  leads : (Setting.mk table (passShapes frame tables) code).Leads
    (passStart entry frame words rows) last
  /-- The other registers have their old values. -/
  kept : keptRegs.all (fun i => (last.reg i).fits (startReg words i) &&
    (place i words 1).isNone && i.blt 49) = true
  /-- The new chaining words are sums. -/
  sums : (List.range words.length).all (sumsTo table last words news) = true
  /-- The old chaining words are still there. -/
  old : (List.range words.length).all (fun k => (nth (.reg 0) k olds).has last (k + 1) &&
    match nth (.reg 0) k olds with
    | .reg _ => true
    | .slot o => (o % 4).beq 0 && Nat.blt o frame) = true

end BtcLean.Impl.ISA.X86.GoBlock
