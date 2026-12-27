import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.RV64.Chain.TempPlace

/-!
# The object that `GetCoin` gives to its caller

The object has the amount, the script and the code word of the entry.

Checked claims:

* `CoinCopied`: the fields of the object after the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The size word of a script object. -/
abbrev sizeWord (n : Nat) : Word := BitVec.ofNat 64 (if n ≤ 28 then n else n + 29)

/-- The amount with the test of the caller. -/
abbrev foundWord (value : Word) : Word := if value = spentValue then 0#64 else 1#64

/-- What the caller's object at `a` has after the copy. -/
structure CoinCopied (p : Permissions) (H : Heap (Data p)) (m : Memory) (a value origin : Word)
    (data : List UInt8) (e : Word) (heap : Memory) : Prop where
  /-- The amount. -/
  amount : readLE heap a 8 = value
  /-- The script. -/
  script : TempScript p H (a + 8#64) data e heap
  /-- A block of the script is new. -/
  fresh : ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b
  /-- The code word. -/
  code : readLE heap (a + 40#64) 4 = origin

end BtcLean.Impl.ISA.RV64.Chain
