import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey

/-!
# The contract of the insert into the script cache

When all scripts of a transaction pass and the option says so, `CheckInputScripts` inserts the
key of the transaction into the script cache with `CuckooCache::cache::insert`. The proof does
not cover its code. It assumes this contract: if the key is that of a transaction whose scripts
pass, the insert keeps the caches valid. It may change its stack and the caches.

Checked claims:

* `RunsInsert` states the contract.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (InputScriptsPass)
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data)
open BtcLean.Impl.ISA.Core.Sha (Buffered)
open Wide

/-- The linked address of the insert into the script cache. -/
abbrev scriptInsertBase : Word := 0x2f8c30#64

/-- From the memory `m₀` on, the insert of the key of a transaction whose scripts pass keeps the
caches valid. -/
def RunsInsert {p : Permissions} {H : Heap (Data p)} (lib : Library) (K : ScriptCaches p H)
    (flags : Flags) (m₀ : Memory) : Prop :=
  ∀ {r : Nat → Word} {m : Memory} {secret : List UInt8} {tx : Tx} {coins : List Coin},
    Frozen p m₀ m → (r 1).toNat % 2 = 0 →
    Owned p.readable p.writable 16 (r 2 - 786432#64, 786432) →
    H.Owned m (r 2 - 786432#64) 786432 → r 10 = K.place + 104#64 →
    Shown p.readable 1 (r 11, 32) → Spells (r 11) (scriptKey secret tx flags) m →
    Buffered m K.place secret → K.holds m → K.covers tx coins →
    InputScriptsPass (scriptCheck flags) coins tx →
    (∀ q ∈ K.ranges, Apart q (r 2 - 786432#64, 786432)) →
      Leads p lib ⟨scriptInsertBase, r, m⟩
        (Handed H ⟨scriptInsertBase, r, m⟩ ((r 2 - 786432#64, 786432) :: K.ranges) fun _ heap =>
          Since H [] ((r 2 - 786432#64, 786432) :: K.ranges) 0 m heap ∧ K.holds heap)

end BtcLean.Impl.ISA.RV64.Chain
