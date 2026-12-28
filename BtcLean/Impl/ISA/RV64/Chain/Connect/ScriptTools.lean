import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectLoop
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptDecides

/-!
# `ConnectBlock` with the proof of `CheckInputScripts`

`ConnectBlock` takes its callees as contracts. The contract for `CheckInputScripts` is now a
theorem, so a caller gives the assumptions of that theorem instead.

Checked claims:

* `ConnectTools.of_scripts`: the tools of `ConnectBlock` follow from the other contracts and from
  the assumptions under which `CheckInputScripts` decides its rule.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell : Word} {C : ConnectContext} {m : Memory}
  {secret : List UInt8} {cost : Tx → List Coin → Nat → Nat}

/-- The tools of `ConnectBlock`, with the contract for `CheckInputScripts` from its proof. -/
theorem ConnectTools.of_scripts (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (coins : Linked p CoreCoinsRV64.image m)
    (headers : HeaderCode p m) (links : Linked p CoreLinksRV64.image m)
    (grows : Linked p CoreHeightsRV64.image m) (early : EarlyTools B lib m)
    (inputs : ChecksInputs V lib m) (access : AccessesCoins V lib m)
    (add : AddsCoins V lib m) (spend : SpendsCoins V lib m)
    (place : readLE m (r 10 + 80#64) 8 + 2656#64 = K.place)
    (built : Built p lib emptyWitnessGuard m) (heaps : lib.Covers (heapLibrary H))
    (hashes : lib.Covers (CoreSha.library p)) (compares : lib.Covers (compareLibrary p))
    (atomics : lib.Covers (AtomicByte.library p)) (texts : lib.Covers (textLibrary p))
    (messages : lib.Covers (messageLibrary H)) (codes : Linked p CoreInitRV64.image m)
    (hasher : Linked p hasherImage m) (blocks : Linked p CoreBlockRV64.image m)
    (mark : Linked p markImage m) (blank : TextAt p 0xae12e8#64 0 m)
    (short : ∀ {v coins F m}, V.holds v coins F m → ShortCoins coins)
    (check : RunsCheck lib K C.flags cost m) (insert : RunsInsert lib K C.flags m)
    (rules : ScriptCacheRules K C.flags m secret)
    (budget : ∀ tx coins, K.covers tx coins →
      scriptsRoom V coins (cost tx coins) ≤ K.need tx coins) :
    ConnectTools B K lib cell r C m :=
  { host, code, coins, headers, links, grows, early, inputs, access, add, spend, place, built,
    scripts := checksScripts heaps hashes compares atomics texts messages host code codes hasher
      blocks mark blank access short check insert rules budget }

end BtcLean.Impl.ISA.RV64.Chain
