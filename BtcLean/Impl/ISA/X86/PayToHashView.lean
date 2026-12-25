import BtcLean.Impl.ISA.X86.PayToHashEngine

/-!
  # The engine at the end of a script on x86-64

  The list names all fields of the engine that Step reads between two scripts.

  Checked claims:
  * Step can read each of them, and a store replaces one entry of the list.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The fields of the engine that change between two scripts, and some that do
not. -/
structure View where
  /-- The verification flags. -/
  flags : Word
  /-- The address of the list of scripts. -/
  list : Word
  /-- The number of scripts. -/
  count : Word
  /-- The capacity of the list. -/
  limit : Word
  /-- The index of the script. -/
  index : Word
  /-- The index of the opcode. -/
  ordinal : Word
  /-- The place after the last OP_CODESEPARATOR. -/
  separator : Word
  /-- The saved stack: its address, length and capacity. -/
  saved : Word × Word × Word
  /-- The number of items on the main stack. -/
  items : Nat
  /-- The number of counted operations. -/
  counted : Word
  /-- The script of the tokenizer: its address, length and capacity. -/
  script : Word × Word × Word
  /-- The offset of the tokenizer. -/
  offset : Word
  /-- The index of its opcode. -/
  seen : Word
  /-- The eight words of the transaction. -/
  tx : Nat → Word
  /-- The index of the input. -/
  input : Word
  /-- The signature cache. -/
  cache : Word := 0
  /-- The value of the tokenizer's error, whose type is nil. -/
  fault : Word := 0
  /-- The address of the witness program. It is zero for an input without one. -/
  program : Word := 0

/-- The entries of the list. All of these spends use script version zero, the
flag for BIP16, a stack array for 1003 items, empty alternate and condition
stacks, and no Taproot context. The tokenizer has no error. -/
abbrev View.fields (v : View) (main : Word) : Fields :=
  [(0, 4, v.flags), (8, 8, v.tx 0), (16, 8, v.tx 1), (24, 8, v.tx 2), (32, 8, v.tx 3),
    (40, 8, v.tx 4), (48, 8, v.tx 5), (56, 8, v.tx 6), (64, 8, v.tx 7), (72, 8, v.input),
    (88, 8, v.cache), (80, 2, 0), (82, 1, 1), (128, 8, v.list), (136, 8, v.count),
    (144, 8, v.limit), (152, 8, v.index), (160, 8, v.ordinal), (168, 8, v.separator),
    (176, 8, v.script.1), (184, 8, v.script.2.1), (192, 8, v.script.2.2), (204, 4, v.offset),
    (208, 4, v.seen), (248, 8, 0), (256, 8, v.fault), (264, 8, v.saved.1), (272, 8, v.saved.2.1),
    (280, 8, v.saved.2.2), (288, 8, main), (296, 8, word v.items), (304, 8, word 1003),
    (312, 1, 0), (328, 8, 0), (360, 8, 0), (376, 8, v.counted), (392, 8, v.program), (424, 8, 0)]

end BtcLean.Impl.ISA.X86.PayToHash
