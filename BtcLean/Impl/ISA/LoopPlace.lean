import BtcLean.Impl.ISA.LoopRows
import BtcLean.Impl.ISA.Ranges
import BtcLean.Script.Interpreter.SigVersion

/-!
  # The objects of btcd's script loop

  The engine of btcd is one record of 440 bytes. It points to the array of the
  main stack, to the array of the altstack and to the list of scripts. In a
  tapscript it also points to a record with the signature budget. This module
  names these addresses and says which bytes an opcode may change. The layout is
  the same on both architectures.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion)

/-- The addresses that stay the same while btcd runs one script. -/
structure Place where
  /-- The engine. -/
  vm : Word
  /-- The array of the main stack. -/
  main : Word
  /-- The array of the altstack, with 1000 rows. -/
  alt : Word
  /-- The list of scripts. -/
  table : Word
  /-- The number of scripts. -/
  count : Nat
  /-- The index of the current script. -/
  index : Nat
  /-- The first byte of the current script. -/
  text : Word
  /-- The capacity of the slice of the current script. -/
  cap : Nat
  /-- The record of the script path in a tapscript. -/
  tap : Word
  /-- The rows of the main stack. The array has 1003 rows at first. btcd moves the
  stack to a larger array when a witness has more items. -/
  rows : Nat := 1003

/-- The words of the engine that never change after its construction. The word at
416 is the amount of the spent output, which the hash of a witness script signs. -/
def fixedWords (vm : Word) : List (Word × Nat) :=
  [(vm, 128), (vm + 288, 8), (vm + 304, 24), (vm + 336, 16), (vm + 432, 8),
    (vm + 416, 8)]

/-- The words of the engine that no opcode changes, but the loop does: the list
of scripts with the two indices, the tokenizer with the saved stack, the fields
for the witness program, and the pointer to the record of the script path. They
are not inputs, so no stack item can point into them. -/
def stillWords (vm : Word) : List (Word × Nat) :=
  [(vm + 128, 40), (vm + 176, 112), (vm + 384, 32), (vm + 424, 8)]

/-- The words of the engine that an opcode may change: the position after the
last OP_CODESEPARATOR, the depths of the two stacks, the slice of open
conditionals and the number of counted opcodes. -/
def openWords (vm : Word) : List (Word × Nat) :=
  [(vm + 168, 8), (vm + 296, 8), (vm + 328, 8), (vm + 352, 24), (vm + 376, 8)]

/-- The two fields of the script path record that an opcode may change: the
position of the last OP_CODESEPARATOR and the signature budget. -/
def tapWords (tap : Word) : SigVersion → List (Word × Nat)
  | .tapscript => [(tap + 24, 4), (tap + 60, 4)]
  | _ => []

/-- Everything that an opcode may change apart from its stack and the heap. The
array of open conditionals starts at `conds` and has `room` words. -/
def cells (pl : Place) (conds : Word) (room : Nat) (version : SigVersion) : List (Word × Nat) :=
  openWords pl.vm ++ [(pl.main, 24 * pl.rows), (pl.alt, 24 * 1000), (conds, 8 * room)] ++
    tapWords pl.tap version

/-- The argument slots above the stack pointer at the entry of a function. An
opcode has at most five argument words. -/
def slots (sp : Word) : Word × Nat := (sp + word 8, 40)

/-- The word that btcd stores for a conditional. The list holds the conditionals
around it. The value 2 marks a conditional inside a branch that does not run. -/
def condWord (c : Bool) (outer : List Bool) : Word :=
  if outer.all id then (if c then 1 else 0) else 2

/-- The array of the open conditionals, with the innermost one first in the
list and last in memory. -/
def Conds (m : Memory) (conds : Word) : List Bool → Prop
  | [] => True
  | c :: outer => readLE m (conds + word (8 * outer.length)) 8 = condWord c outer ∧
      Conds m conds outer

end BtcLean.Impl.ISA.Loop
