import BtcLean.Impl.ISA.SegwitFields

/-!
  # The engine at the entry of btcd's verifyWitnessProgram
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the engine that the function reads or writes. -/
structure Setup where
  /-- The list of scripts. -/
  list : Word
  /-- Its length. -/
  count : Nat
  /-- Its capacity. -/
  limit : Nat
  /-- The index of the script. -/
  index : Nat
  /-- The number of items on the main stack. -/
  items : Nat
  /-- The first byte of the program. -/
  data : Word
  /-- Its size. -/
  size : Nat
  /-- The capacity of its slice. -/
  room : Word

/-- These words at their offsets. The array of the main stack is `main`, and the
version of the program is zero. The altstack is empty, and the counters of opcodes are
zero. -/
abbrev Setup.fields (v : Setup) (main : Word) : Fields :=
  [(80, 2, 0), (128, 8, v.list), (136, 8, word v.count), (144, 8, word v.limit),
    (152, 8, word v.index), (160, 8, 0), (288, 8, main), (296, 8, word v.items),
    (304, 8, word 1003), (328, 8, 0), (376, 8, 0), (384, 8, 0), (392, 8, v.data),
    (400, 8, word v.size), (408, 8, v.room)]

/-- The same words without the header of the main stack. A witness with many items can move the
table of this stack. -/
abbrev Setup.others (v : Setup) : Fields :=
  [(80, 2, 0), (128, 8, v.list), (136, 8, word v.count), (144, 8, word v.limit),
    (152, 8, word v.index), (160, 8, 0), (328, 8, 0), (376, 8, 0), (384, 8, 0), (392, 8, v.data),
    (400, 8, word v.size), (408, 8, v.room)]

end BtcLean.Impl.ISA.X86.WitnessStart
