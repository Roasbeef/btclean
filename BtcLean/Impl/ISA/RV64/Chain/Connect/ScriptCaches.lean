import BtcLean.Impl.ISA.RV64.Chain.Coins.Through

/-!
# The caches for scripts

`ConnectBlock` receives an object with two caches: one for signatures and one for transactions with
valid scripts. An entry in the second cache lets `CheckInputScripts` skip the scripts of a
transaction. So the proof needs a fact about the entries. Other code of `ConnectBlock` does not
touch the caches, and the fact stays true while their bytes are the same.

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The caches for scripts. -/
structure ScriptCaches (p : Permissions) (H : Heap (Data p)) where
  /-- The address of the object. -/
  place : Word
  /-- The memory of the caches. `CheckInputScripts` may change it. -/
  ranges : List (Word × Nat)
  /-- The caches are in a valid state. -/
  holds : Memory → Prop
  /-- The transactions, with the coins that they spend, for which the entries of the caches are
  right. -/
  covers : Tx → List Coin → Prop
  /-- The room that the check of the scripts of a transaction needs. -/
  need : Tx → List Coin → Nat
  /-- The state is still valid when the bytes of the caches are the same. -/
  after : ∀ {m heap}, holds m → Frozen p m heap →
    (∀ q ∈ ranges, Copy m heap q.1 q.1 q.2) → holds heap

end BtcLean.Impl.ISA.RV64.Chain
