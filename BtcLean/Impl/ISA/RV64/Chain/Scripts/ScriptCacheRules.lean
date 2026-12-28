import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptCaches
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptTable

/-!
# What the script cache must give

`CheckInputScripts` reads the script cache before it checks a transaction. The memory of the caches
is a parameter of the contract, so the facts about the script cache are assumptions. The key is a
hash, so the rule that a stored key stands for scripts that pass rests on the insert and on the
collision resistance of SHA-256. It is an assumption here.

Checked claims:

* `ScriptCacheRules`: the facts that the proof of `CheckInputScripts` uses. This is a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (Buffered)
open BtcLean.Consensus (InputScriptsPass)
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data)
open Wide

/-- From the memory `m₀` on, the valid states of the caches have a script cache with the salt
`secret`. Its table and its bits can be read and written, a hit leaves the state valid, and the
key of a stored transaction stands for scripts that pass. -/
structure ScriptCacheRules {p : Permissions} {H : Heap (Data p)} (K : ScriptCaches p H)
    (flags : Flags) (m₀ : Memory) (secret : List UInt8) : Prop where
  /-- The salt is short. -/
  short : secret.length < 2 ^ 32
  /-- The hasher of the cache holds the salt. -/
  hasher : ∀ {m}, Frozen p m₀ m → K.holds m → Buffered m K.place secret
  /-- The table of the entries. The bits that a hit sets are in the memory of the caches. -/
  table : ∀ {r : Nat → Word} {m}, Frozen p m₀ m → K.holds m →
    (∀ q ∈ K.ranges, Apart q (scriptStack r)) →
      ∃ table marks entries, ScriptTable p r K.place table marks entries m ∧
        (∃ q ∈ K.ranges, Part (marks, (entries.length + 7) / 8) q) ∧
        (∀ heap, Frozen p m heap →
          Changes [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)] m heap →
            K.holds heap) ∧
        ∀ tx coins, K.covers tx coins → scriptKey secret tx flags ∈ entries →
          InputScriptsPass (scriptCheck flags) coins tx

end BtcLean.Impl.ISA.RV64.Chain
