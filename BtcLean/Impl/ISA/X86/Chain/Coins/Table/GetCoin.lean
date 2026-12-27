import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Bytes
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Code
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Head
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Place
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Return
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Start

/-!
# `GetCoin` of a cache on x86-64

`GetCoin` asks `FetchCoin` for the entry and copies it. So the machine code of a cache gives the
coins of that cache, and another cache can be on it. The proofs compose level by level.

Checked claims:

* `leads_giveCoin`: the result of the function.
* `cache_gets`: if the code of the view below gives the coins of that view, the code of the cache
  gives the coins of the cache.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheEntryAt CacheShape CoinBase CoinSource Entry EntryCoin
  coinScriptLimit foundWord spentValue)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {m m₀ heap : Memory} {e : Entry}

/-- The function copies the entry and returns. -/
theorem giveEntry (site : GiveSite p lib H B coins F o k fs r m)
    (frame : GiveFrame p lib H fs r u m heap)
    (start : GiveStarted p H B coins F o k r m (u 0) heap) (at_ : u 0 = e.node)
    (live : e.node ≠ 0#64) (entry : CacheEntryAt (user p) H e heap) (settled : e.lent = false)
    (here : coins.lookup o = e.coin)
    (off : ∀ q ∈ giveRanges r, Apart q e.range ∧ ∀ b ∈ e.blocks, Apart q b) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase + 42#64, u, g, heap, fs⟩
      (GetBack (cacheBase B) (k + 208) r f fs coins F o m) := by
  have call := start.call site
  have empty := start.empty site
  have copy (value origin : Word) (data : List UInt8) (d : Word)
      (source : CoinSource (user p) H (giveRanges r) e.node value origin data d heap) :
      Leads p lib ⟨coreAMD64CacheGetCoinBase + 42#64, u, g, heap, fs⟩
        (Reached (coreAMD64CacheGetCoinBase + 264#64) fs fun q out =>
          GiveRun p lib H fs value 1 r m heap e.node q out ∧
            ((q 0).setWidth 8).setWidth 64 = foundWord value ∧
              ∃ x, RV64.Chain.CoinCopied (user p) H heap (r 2) value origin data x out) := by
    refine (giveHead call frame source empty at_ live).bind fun t hold => ?_
    obtain ⟨pc, tls, run, q14, q12, q15, q1, q13, empty⟩ := hold
    obtain ⟨_, q, g', out, seg⟩ := t
    change seg = fs at tls
    dsimp only at pc run q14 q12 q15 q1 q13 empty
    subst pc seg
    refine (givePlace call source.few run q14 q12 q15 q1 q13 empty).bind fun t hold => ?_
    obtain ⟨pc, tls, run, q14, q12, q15, q1, q13, x, place⟩ := hold
    obtain ⟨_, q, g', out, seg⟩ := t
    change seg = fs at tls
    dsimp only at pc run q14 q12 q15 q1 q13 place
    subst pc seg
    refine (giveBytes call source run q14 q12 q15 q1 q13 place).bind fun t hold => ?_
    obtain ⟨pc, tls, run, script, fresh⟩ := hold
    obtain ⟨_, q, g', out, seg⟩ := t
    change seg = fs at tls
    dsimp only at pc run script fresh
    subst pc seg
    exact (giveCode call source run script fresh).mono fun t hold =>
      ⟨hold.1, hold.2.1, hold.2.2.1, hold.2.2.2.1, x, hold.2.2.2.2⟩
  have coin := entry.coin
  unfold EntryCoin at coin
  split at coin
  · rename_i gone
    obtain ⟨value, size⟩ := coin.resolve_left (by simp [settled])
    rw [BitVec.add_assoc] at size
    have source : CoinSource (user p) H (giveRanges r) e.node _ _ _ _ heap :=
      .ofSpent value size entry.own entry.taken fun q mem => (off q mem).1
    refine (copy _ _ _ _ source).bind fun t hold => ?_
    obtain ⟨pc, tls, run, answer, d, copied⟩ := hold
    obtain ⟨_, q, g', out, seg⟩ := t
    change seg = fs at tls
    dsimp only at pc run answer copied
    subst pc seg
    refine giveReturn site run.frame ?_
    rw [answer]
    exact start.spent site (here.trans gone) run.since run.still copied
  · rename_i c some
    have source : CoinSource (user p) H (giveRanges r) e.node _ _ _ _ heap :=
      .ofCoin coin entry.own entry.taken (site.view.1 o c (here.trans some))
        (fun q mem => (off q mem).1) fun b mem q inside => (off q inside).2 b (by
          rw [Entry.blocks, some]
          exact mem)
    refine (copy _ _ _ _ source).bind fun t hold => ?_
    obtain ⟨pc, tls, run, answer, d, copied⟩ := hold
    obtain ⟨_, q, g', out, seg⟩ := t
    change seg = fs at tls
    dsimp only at pc run answer copied
    subst pc seg
    refine giveReturn site run.frame ?_
    rw [answer, foundWord, ite_eq_right coin.unspent]
    exact start.found site (here.trans some) run.since run.still coin.unspent coin.high copied

set_option maxRecDepth 65536 in
/-- `GetCoin` for a cache. -/
theorem leads_giveCoin (gets : GetsCoins B k lib fs m)
    (site : GiveSite p lib H B coins F o k fs r m) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase, r, f, m, fs⟩
      (GetBack (cacheBase B) (k + 208) r f fs coins F o m) := by
  refine (giveStart (f := f) gets site).bind fun t hold => ?_
  obtain ⟨at_, tls, frame, start⟩ := hold
  obtain ⟨_, u, g, heap, seg⟩ := t
  change seg = fs at tls
  dsimp only at at_ frame start
  subst at_ seg
  have setting := frame.setting
  have code' := setting.code .cacheGetCoin
  by_cases zero : u 0 = 0#64
  · have done := start.missing site zero setting
    x_run code' 264
    x_run code' 264
    have frame' : GiveFrame p lib H fs r (put u 0 0#64) m heap :=
      frame.after .refl (fun _ _ => rfl) (by
        simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0)] using frame.df)
        rfl rfl
    exact giveReturn site frame' done
  · have whole := start
    obtain ⟨z, w, under, G, holds, step, found⟩ := start
    obtain ⟨e, mem, key, at_⟩ := found.resolve_left fun both => zero both.1
    have off := GiveStarted.off site step
    have entry := holds.cache.entries e mem
    have inside : ∀ q ∈ giveRanges r, Apart q e.range ∧ ∀ b ∈ e.blocks, Apart q b :=
      fun q here =>
        have clear := fun f mem => off q here f (List.mem_append_left _ mem)
        ⟨holds.cache.node_off mem clear, CacheShape.block_off mem clear⟩
    exact giveEntry site frame whole at_ (at_ ▸ zero) entry (holds.means.settled e mem)
      (key ▸ holds.means.here e mem) inside

/-- The machine code of `GetCoin` gives the coins of the cache. -/
theorem cache_gets (setting : CoinSetting p lib H fs m₀) (gets : GetsCoins B k lib fs m₀)
    (deep : 4360 ≤ k) (round : k % 16 = 8) (target : Canonical B.code) :
    GetsCoins (cacheBase B) (k + 208) lib fs m₀ :=
  fun same site => leads_giveCoin (gets.frozen same)
    ⟨site, setting.frozen same, deep, round, target⟩

end BtcLean.Impl.ISA.X86.Chain
