import BtcLean.Impl.ISA.X86.MultisigCounters

/-!
  # The registers at the head of the walk in btcd's opcodeCheckMultiSig

  At the head of the walk five more registers hold the engine, the script code
  and the position of the last used key on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers at the head of the walk after `j` keys and `i` matched
signatures. The opcode subtracts one from the number of keys that are left
only after this point. -/
structure Walking (c : Call) (t : Taken) (i j : Nat) (r : Nat → Word) : Prop where
  /-- The tables and the counters. -/
  counters : Counters c t i (c.keys.length - j + 1) r
  /-- The engine. -/
  engine : r 0 = c.vm
  /-- The slice of the script code. -/
  slice : r 2 = t.src ∧ r 10 = word t.code.length ∧ r 9 = word t.cap
  /-- The position of the last used key. -/
  used : r 6 = word j - 1

end BtcLean.Impl.ISA.X86.Multisig
