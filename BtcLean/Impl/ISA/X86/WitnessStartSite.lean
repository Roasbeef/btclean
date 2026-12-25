import BtcLean.Impl.ISA.X86.WitnessStartCode

/-!
  # The two places that append the new script on x86-64

  The function appends the script of a version-zero program to the list of
  scripts. Then it asks SetStack to replace the main stack by the witness. The
  code exists two times: for a key hash and for a script hash.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- One of the two places. -/
structure Site where
  /-- The offset after the call of checkScriptParses. -/
  parsed : Nat
  /-- The offset after the call of growslice. -/
  grown : Nat
  /-- The offset where the list has room. -/
  roomy : Nat
  /-- The offset after the call of SetStack. -/
  filled : Nat
  /-- The frame offset of the address of the script. -/
  data : Nat
  /-- The frame offset of its length. -/
  size : Nat
  /-- The frame offset of its capacity. -/
  room : Nat
  /-- The number of witness items that do not go to the stack. -/
  less : Nat

/-- The place for a key hash. -/
abbrev short : Site := ⟨201, 267, 328, 453, 232, 176, 184, 0⟩

/-- The place for a script hash. The script is the last witness item. -/
abbrev long : Site := ⟨872, 938, 999, 1125, 224, 152, 168, 1⟩

/-- The slice of the script in the frame. -/
abbrev Site.slice (c : Site) (data room : Word) (len : Nat) (l : Fields) : Fields :=
  (c.size, 8, word len) :: (c.room, 8, room) :: (c.data, 8, data) :: l

end BtcLean.Impl.ISA.X86.WitnessStart
