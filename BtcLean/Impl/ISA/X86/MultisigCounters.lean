import BtcLean.Impl.ISA.X86.MultisigTaken

/-!
  # The registers of the walk in btcd's opcodeCheckMultiSig on x86-64

  The walk keeps the two tables and four counters in seven registers. After
  each call it loads them from the frame again.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers after `i` matched signatures, with `more` as the number of
keys that are left. -/
structure Counters (c : Call) (t : Taken) (i more : Nat) (r : Nat → Word) : Prop where
  /-- The number of signatures that are left. -/
  left : r 1 = word (c.sigs.length - i)
  /-- The number of keys that are left. -/
  more : r 8 = word more
  /-- The number of matched signatures. -/
  index : r 3 = word i
  /-- The number of signatures. -/
  count : r 11 = word c.sigs.length
  /-- The table of the signatures. -/
  sigs : r 12 = t.sigs
  /-- The number of keys. -/
  total : r 13 = word c.keys.length
  /-- The table of the keys. -/
  keys : r 15 = t.keys

end BtcLean.Impl.ISA.X86.Multisig
