import BtcLean.Impl.ISA.StackInput

/-!
  # The current script of the btcd script engine

  The engine keeps all scripts in a table, with the index of the current one
  and the position after the last executed OP_CODESEPARATOR. The script code
  starts at that position. Both targets use the same record.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The script that the engine runs, and how far it may reach back. -/
structure Cursor where
  /-- The engine's array of script slices. -/
  table : Word
  /-- The number of scripts. -/
  count : Nat
  /-- The current script. -/
  index : Nat
  /-- The first byte of the current script. -/
  text : Word
  /-- The capacity of its slice. -/
  cap : Nat
  /-- The offset after the last executed OP_CODESEPARATOR. -/
  sep : Nat

/-- The first byte of the script code. Go keeps the pointer when no capacity
is left. -/
def Cursor.src (cur : Cursor) : Word :=
  if cur.sep = cur.cap then cur.text else cur.text + word cur.sep

/-- The slice record of the current script. -/
def Cursor.record (cur : Cursor) : Word := cur.table + word cur.index * 24

end BtcLean.Impl.ISA.RV64.SigParse
