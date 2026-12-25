import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.SegwitFields

/-!
  # The engine when it starts a version-zero witness program

  The list names the fields of the engine that Step and verifyWitnessProgram read
  after the script with the witness program.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The fields of the engine that change between two scripts, and some that do
not. -/
structure View where
  /-- The verification flags. -/
  flags : Word
  /-- The array of pointers to the inputs of the transaction. -/
  inputs : Word
  /-- The number of inputs. -/
  size : Nat
  /-- The number of the input. -/
  input : Nat
  /-- The mark of a P2SH input. -/
  mark : Word
  /-- The address of the list of scripts. -/
  list : Word
  /-- The number of scripts. -/
  count : Nat
  /-- The capacity of the list. -/
  limit : Nat
  /-- The index of the script. -/
  index : Nat
  /-- The index of the opcode. -/
  ordinal : Word
  /-- The number of counted operations. -/
  counted : Word
  /-- The number of items on the main stack. -/
  items : Nat
  /-- The version of the witness program. -/
  number : Word
  /-- The first byte of the witness program. -/
  data : Word
  /-- Its size. -/
  length : Nat
  /-- The capacity of its slice. -/
  room : Word

/-- The place of the script that leaves a witness program, with the mark of a P2SH input.
It is the output script, or it is the redeem script. -/
def Precedes (index count : Nat) (mark : Word) : Prop :=
  (index = 1 ∧ count = 2 ∧ mark = 0) ∨ (index = 2 ∧ count = 3 ∧ mark = 1)

/-- This script is the last one of the list. -/
theorem Precedes.last {index count : Nat} {mark : Word} (h : Precedes index count mark) :
    count = index + 1 ∧ count ≤ 3 := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide

/-- The entries of the list. The altstack is empty, and there is no Taproot
context. The array of the main stack is `main`. -/
abbrev View.fields (v : View) (main : Word) : Fields :=
  [(0, 4, v.flags), (16, 8, v.inputs), (24, 8, word v.size), (72, 8, word v.input), (80, 2, 0),
    (82, 1, v.mark), (128, 8, v.list), (136, 8, word v.count), (144, 8, word v.limit),
    (152, 8, word v.index), (160, 8, v.ordinal), (288, 8, main), (296, 8, word v.items),
    (304, 8, word 1003), (328, 8, 0), (376, 8, v.counted), (384, 8, v.number), (392, 8, v.data),
    (400, 8, word v.length), (408, 8, v.room), (424, 8, 0)]

end BtcLean.Impl.ISA.X86.WitnessTurn
