import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptCheckSite
import BtcLean.Script.Spend.ScriptCheck

/-!
# The contract of `CScriptCheck::operator()`

The call runs the script check of one input. Its result is the Lean judgment of that input. It may
change its stack, the error code of the object and the caches.

Checked claims:

* `RunsCheck` states the contract.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data)
open Wide

/-- The linked address of `CScriptCheck::operator()`. -/
def coreRV64ScriptCheckBase : Word := 0x2c48c4#64

/-- The parts of the memory that the check may change. -/
abbrev scriptCheckRanges {p : Permissions} {H : Heap (Data p)} (K : ScriptCaches p H)
    (r : Nat → Word) :
    List (Word × Nat) :=
  (r 2 - 786432#64, 786432) :: (r 10 + 60#64, 4) :: K.ranges

/-- From the memory `m₀` on, the machine code of the check decides the script judgment of its
input. The check of input `i` needs at most `cost tx coins i` units of the heap. -/
def RunsCheck {p : Permissions} {H : Heap (Data p)} (lib : Library) (K : ScriptCaches p H)
    (flags : Flags) (cost : Tx → List Coin → Nat → Nat) (m₀ : Memory) : Prop :=
  ∀ {cell r tx coins i coin data b d outs m}, Frozen p m₀ m →
    ScriptCheckSite p lib H K flags cell r tx coins i coin data b d outs m →
      (∃ k, H.room m (k + cost tx coins i)) →
        Leads p lib ⟨coreRV64ScriptCheckBase, r, m⟩
          (Handed H ⟨coreRV64ScriptCheckBase, r, m⟩ (scriptCheckRanges K r) fun q heap =>
            q 10 = (if scriptCheck flags coins i tx then 1#64 else 0#64) ∧
              Since H [] (scriptCheckRanges K r) (cost tx coins i) m heap ∧ K.holds heap)

end BtcLean.Impl.ISA.RV64.Chain
