import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.SegwitFields

/-!
  # What btcd's opcodeCheckMultiSig has gathered before its walk on x86-64

  Before the opcode walks over the keys, it has moved the operands into its
  tables and has removed the signatures from the script code. The walk only
  reads these objects, apart from two marks in each signature record.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The tables and the script code of one call. -/
structure Taken where
  /-- The table of the keys. -/
  keys : Word
  /-- The table of the signatures. -/
  sigs : Word
  /-- The records of the signatures. -/
  recs : List Word
  /-- The first byte of the script code. -/
  src : Word
  /-- The capacity of its slice. -/
  cap : Nat
  /-- The script code without the signatures. -/
  code : List UInt8

/-- The words of the frame that the walk leaves alone. -/
abbrev walkWords (c : Call) (t : Taken) : Fields :=
  [(304, 8, t.src), (144, 8, word t.code.length), (152, 8, word t.cap),
    (112, 8, word c.sigs.length), (280, 8, t.sigs), (168, 8, word c.keys.length), (320, 8, t.keys),
    (336, 8, c.vm + 288), (632, 8, c.vm), (592, 8, c.back)]

/-- The words of the frame during the pass that takes the key `j` after `i`
matched signatures. -/
abbrev passWords (c : Call) (t : Taken) (i j : Nat) : Fields :=
  (128, 8, word i) :: (216, 8, word (c.keys.length - j)) :: (184, 8, word j) ::
    (208, 8, word (c.sigs.length - i)) :: walkWords c t

end BtcLean.Impl.ISA.X86.Multisig
