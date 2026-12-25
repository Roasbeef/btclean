import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # The registers of the walk of btcd's RV64 opcodeCheckMultiSig

  The walk over the keys keeps twelve values in registers. After each call it
  loads them from the frame again. The structure names the registers once, so
  that every way back to the head of the walk has the same conclusion.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV

/-- The registers of the walk. The word `i` counts the matched signatures,
`left` the signatures that have no match yet, and `more` the keys that the walk
has not used. -/
structure Walking (sp vm src len cap keys sigs n k i left more : Word) (r : Nat → Word) :
    Prop where
  /-- The frame. -/
  stack : r 2 = sp
  /-- The first byte of the script code. -/
  source : r 5 = src
  /-- The length of the script code. -/
  length : r 6 = len
  /-- The capacity of the script code. -/
  room : r 8 = cap
  /-- The size of a slice. -/
  width : r 7 = 24
  /-- The number of keys that are left. -/
  more : r 9 = more
  /-- The engine. -/
  engine : r 10 = vm
  /-- The number of matched signatures. -/
  index : r 11 = i
  /-- The number of signatures. -/
  count : r 12 = k
  /-- The table of keys. -/
  keys : r 15 = keys
  /-- The table of signatures. -/
  sigs : r 16 = sigs
  /-- The number of keys. -/
  total : r 17 = n
  /-- The number of signatures that are left. -/
  left : r 18 = left

/-- The same walk with other registers, when these thirteen are unchanged. -/
macro "still " w:term:max : term => `(⟨($w).stack, ($w).source, ($w).length, ($w).room,
  ($w).width, ($w).more, ($w).engine, ($w).index, ($w).count, ($w).keys, ($w).sigs,
  ($w).total, ($w).left⟩)

end BtcLean.Impl.ISA.RV64.Multisig
