import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # The registers of Tuck after its first push on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Method.Tuck

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers after the first push hold both items. -/
structure Both (stk : Word) (x y : Item) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 5 = stk
  /-- The size of a record. -/
  step : r 8 = 24
  /-- The first item. -/
  first : r 16 = x.ptr ∧ r 7 = word x.bytes.length ∧ r 9 = word x.cap
  /-- The second item. -/
  second : r 10 = y.ptr ∧ r 11 = word y.bytes.length ∧ r 12 = word y.cap

end BtcLean.Impl.ISA.RV64.Method.Tuck
