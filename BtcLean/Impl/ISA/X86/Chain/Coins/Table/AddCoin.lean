import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Return

/-!
# `AddCoin` of Core's coin cache on x86-64

`CCoinsViewCache::AddCoin` moves a coin of the caller into the cache. It leaves out a coin with an
unspendable script. The cache is on top of any view.

Checked claims:

* `leads_storeCoin`: after the call the cache stands for the coins with the new one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape CoinBase)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r : Nat → Word} {f : Flags} {m : Memory}

/-- `AddCoin` for the cache at `v`, the outpoint `o` and the coin `c`. -/
theorem leads_storeCoin (site : StoreSite p lib H B v coins s w under G o c d fs r m) :
    Leads p lib ⟨coreAMD64AddCoinBase, r, f, m, fs⟩
      (StoreDone H B v coins s w under G o c d fs r f m) := by
  refine (storeStart (f := f) site).bind fun t hold => ?_
  rcases hold with ⟨spend, now⟩ | ⟨spend, now⟩
  · obtain ⟨at_, fsb, opened, u12, u13, u5, u14⟩ := now
    obtain ⟨_, u, g, heap, seg⟩ := t
    change seg = fs at fsb
    subst at_ fsb
    have ready : Leads p lib ⟨coreAMD64AddCoinBase + 82#64, u, g, heap, seg⟩
        (StoreChoice p lib H B seg v coins s w under G o r m) := by
      refine (storeNode (g := g) site opened u12 u13 u5 u14).bind fun t hold => ?_
      obtain ⟨at_, fsb, node⟩ := hold
      obtain ⟨_, q, g', out, seg'⟩ := t
      change seg' = seg at fsb
      subst at_ fsb
      refine (storeSize (f := g') site node).bind fun t hold => ?_
      obtain ⟨at_, fsb, look⟩ := hold
      obtain ⟨_, q', g'', mid, seg''⟩ := t
      change seg'' = seg' at fsb
      subst at_ fsb
      refine (storeFind (f := g'') site look).bind fun t hold => ?_
      obtain ⟨_, a, b, n, seg3⟩ := t
      rcases hold with ⟨at_, fsb, found⟩ | ⟨at_, fsb, missing⟩ <;> change seg3 = seg'' at fsb <;>
        subst at_ fsb
      · exact storeReturned site found
      · exact storeInsert site missing
    refine ready.bind fun t choice => ?_
    have moved : Leads p lib t (Reached (coreAMD64AddCoinBase + 742#64) seg
        (StoreMoved p lib H B seg v coins s w under G o c d r m)) := by
      obtain ⟨_, q, g', out, seg'⟩ := t
      rcases choice with ⟨allow, at_, fsb, now⟩ | ⟨deny, at_, fsb, now⟩ <;>
        change seg' = seg at fsb <;> subst at_ fsb
      · exact storeOver site now
      · exact storeNew site now ((site.fresh spend).resolve_left fun no => no deny)
    refine moved.bind fun t hold => ?_
    obtain ⟨at_, fsb, now⟩ := hold
    obtain ⟨_, q, g', out, seg'⟩ := t
    change seg' = seg at fsb
    subst at_ fsb
    refine (storeMark (f := g') site now).bind fun t hold => ?_
    obtain ⟨at_, fsb, marked⟩ := hold
    obtain ⟨_, q', g'', mid, seg''⟩ := t
    change seg'' = seg' at fsb
    subst at_ fsb
    refine (storeCount (f := g'') site marked).bind fun t hold => ?_
    obtain ⟨at_, fsb, counted⟩ := hold
    obtain ⟨_, a, b, n, seg3⟩ := t
    change seg3 = seg'' at fsb
    subst at_ fsb
    exact storeReturn site counted.1 (counted.back spend)
  · obtain ⟨at_, fsb, opened, changes⟩ := now
    obtain ⟨_, u, g, heap, seg⟩ := t
    change seg = fs at fsb
    subst at_ fsb
    exact storeReturn site opened (site.unchanged spend changes)

end BtcLean.Impl.ISA.X86.Chain
