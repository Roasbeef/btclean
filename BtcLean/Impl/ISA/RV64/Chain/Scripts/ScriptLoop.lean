import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptRun
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptSaved
import BtcLean.Impl.ISA.RV64.WideTactic
import BtcLean.Script.Spend.ScriptCheck

/-!
# The loop that checks the scripts

The loop builds one object for each input and calls the check on it. It stops at the first input
that fails.

Checked claims:

* `scriptCost_mono`: the cost of the checks grows with their number.
* `ScriptLoop` states what holds after `i` checks.
* `ScriptLoop.keeps`: the facts survive code that keeps the registers of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data)
open Wide

/-- The units of the heap that the first `i` checks need. Each check may copy its script into a
block and then needs `cost j` units for the check itself. -/
def scriptCost (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => scriptCost cost i + (cost i + 1)

/-- More checks need more room. -/
theorem scriptCost_mono (cost : Nat → Nat) {i j : Nat} (le : i ≤ j) :
    scriptCost cost i ≤ scriptCost cost j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The registers and the memory `mm` after the checks of the first `i` inputs. -/
structure ScriptLoop (p : Permissions) (lib : Library) (H : Heap (Data p))
    (K : ScriptCaches p H) (cell : Word) (r : Nat → Word) (flags : Flags) (tx : Tx)
    (coins : List Coin) (b : Word) (cost : Nat → Nat) (entry : Memory) (i : Nat)
    (u : Nat → Word) (mm : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 752#64
  /-- The vector for checks by other threads, which is null. -/
  u18 : u 18 = 0#64
  /-- The transaction. -/
  u19 : u 19 = r 10
  /-- The largest size of a script inside its object. -/
  u20 : u 20 = 28#64
  /-- The data object. -/
  u22 : u 22 = r 16
  /-- The option to store signature checks. -/
  u23 : u 23 = r 14
  /-- The mask of 32 bits. -/
  u25 : u 25 = 0xffffffff#64
  /-- The signature cache. -/
  u26 : u 26 = K.place + 200#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r
  /-- The mask of the number of inputs. -/
  mask : readLE mm (r 2 - 712#64) 8 = 0x0fffffffffffffff#64
  /-- The address of the object for a script check. -/
  check : readLE mm (r 2 - 728#64) 8 = r 2 - 384#64
  /-- The key of the transaction. -/
  key : Copy entry mm (r 2 - 608#64) (r 2 - 608#64) 32
  /-- The frame. -/
  saved : ScriptSaved p lib cell r flags mm
  /-- The read-only memory. -/
  same : Frozen p entry mm
  /-- The changes and the cost. -/
  since : Since H [] (runRanges K r) (scriptCost cost i) entry mm
  /-- The caches are in a valid state. -/
  caches : K.holds mm
  /-- The first `i` inputs pass. -/
  good : ∀ j < i, scriptCheck flags coins j tx = true

/-- The facts survive code that keeps the registers of the loop. -/
theorem ScriptLoop.keeps {p : Permissions} {lib : Library} {H : Heap (Data p)}
    {K : ScriptCaches p H} {cell b : Word} {r u w : Nat → Word} {flags : Flags} {tx : Tx}
    {coins : List Coin} {cost : Nat → Nat} {entry mm : Memory} {i : Nat}
    (h : ScriptLoop p lib H K cell r flags tx coins b cost entry i u mm)
    (same : Keeps [2, 3, 4, 18, 19, 20, 22, 23, 25, 26] w u) :
    ScriptLoop p lib H K cell r flags tx coins b cost entry i w mm :=
  { h with
    u2 := (same 2 (by decide)).trans h.u2
    u18 := (same 18 (by decide)).trans h.u18
    u19 := (same 19 (by decide)).trans h.u19
    u20 := (same 20 (by decide)).trans h.u20
    u22 := (same 22 (by decide)).trans h.u22
    u23 := (same 23 (by decide)).trans h.u23
    u25 := (same 25 (by decide)).trans h.u25
    u26 := (same 26 (by decide)).trans h.u26
    kept := fun k mem => (same k (by revert mem; revert k; decide)).trans (h.kept k mem) }

end BtcLean.Impl.ISA.RV64.Chain
