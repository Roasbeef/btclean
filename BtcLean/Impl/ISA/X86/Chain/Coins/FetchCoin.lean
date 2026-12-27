import BtcLean.Impl.ISA.RV64.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# What `CCoinsViewCache::FetchCoin` does for its callers on x86-64

The function returns the address of an entry of the cache. It loads the entry from the
view below when it is not in the cache. The coin of the entry follows its first 72
bytes. An outpoint without a coin gives a null pointer, or an entry whose coin has the
amount -1.

Checked claims:

* `leads_fetch`: a call of the function and the rest of its caller.
* `leads_fetched`: the same for a caller that only stores the guard. `AccessCoin` and
  `HaveCoin` are such functions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (EntryShown Spread Through Watching changes_frozen fixed_copy
  taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs x : Word} {r w : Nat → Word} {f g : Flags} {coins : UtxoSet} {F : List (Word × Nat)}
  {o : OutPoint} {m m₀ mid : Memory} {post : State → Prop}

/-- The result of `FetchCoin`: the view stands for the same set, and the entry at
RAX shows the coin. -/
def FetchBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64FetchCoinBase, r, f, m, fs⟩ (F ++ [(r 4 - 65512#64, 65512)]) fun q heap =>
    Through H (V.room (r 7)) F [(r 4 - 65512#64, 65512)] V.cost m heap ∧ ∃ F', Spread H m F F' ∧
      V.holds (r 7) coins F' heap ∧ EntryShown (user p) H F' (q 0) (coins.lookup o) heap

/-- From the memory `m₀` on, the machine code of `FetchCoin` gives the entry of a coin that
the view stands for. -/
def FetchesCoins (V : CoinView p H) (lib : Library) (fs : Word) (m₀ : Memory) : Prop :=
  ∀ {r f coins F o m}, Frozen (user p) m₀ m → CoinSite V 65512 r coins F o m →
    Leads p lib ⟨coreAMD64FetchCoinBase, r, f, m, fs⟩ (FetchBack V r f fs coins F o m)

/-- It does so from any later memory on. -/
theorem FetchesCoins.frozen (h : FetchesCoins V lib fs m₀) (same : Frozen (user p) m₀ m) :
    FetchesCoins V lib fs m := fun later => h (same.trans later)

/-- A call of `FetchCoin` and the rest of its caller. -/
theorem leads_fetch (fetch : FetchesCoins V lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : CoinSite V 65512 r coins F o m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap F', q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Frozen (user p) m heap →
      Through H (V.room (r 7)) F [(r 4 - 65512#64, 65512)] V.cost m heap → Spread H m F F' →
      V.holds (r 7) coins F' heap → EntryShown (user p) H F' (q 0) (coins.lookup o) heap →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64FetchCoinBase, r, f, m, fs⟩ post := by
  refine leads_handed (fetch later site) keep fun q g heap top kept df _ back same => ?_
  obtain ⟨step, F', new, view, shown⟩ := back
  exact k q g heap F' top kept df same step new view shown

/-- The call of a function with a frame of 24 bytes that got the call for the same coin. The
function has stored a copy of the guard. -/
theorem leads_fetched (host : Host p lib fs) (fetch : FetchesCoins V lib fs m₀)
    (later : Frozen (user p) m₀ m) (site : CoinSite V 65544 r coins F o m)
    (stores : Changes [(r 4 - 32#64, 32)] m mid) (ret : readLE mid (r 4 - 32#64) 8 = x)
    (link : Canonical x) (sg : readLE mid (r 4 - 16#64) 8 = readLE mid (fs + 40#64) 8)
    (df : Forward w) (w4 : w 4 = r 4 - 32#64) (kept : Keeps saved w r) (w7 : w 7 = r 7)
    (w6 : w 6 = r 6)
    (k : ∀ q g out F', q 4 = r 4 - 24#64 → Keeps saved q r → Forward q →
      Watching V (r 4 - 65544#64, 65544) (r 7) coins F m (0 + V.cost) F' out →
      readLE out (r 4 - 16#64) 8 = readLE out (fs + 40#64) 8 →
      readLE out (r 4) 8 = readLE m (r 4) 8 →
      EntryShown (user p) H F' (q 0) (coins.lookup o) out → Leads p lib ⟨x, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64FetchCoinBase, w, g, mid, fs⟩ post := by
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have part : Part (r 4 - 32#64, 32) (r 4 - 65544#64, 65544) := by region
  have most : Part (r 4 - 65544#64, 65544) (r 4 - 65544#64, 65552) := by region
  have frame : Part (r 4 - 16#64, 24) (r 4 - 65544#64, 65552) := by region
  have same := changes_frozen (p := user p) stores (by simpa using by region)
  have now := Watching.start (Q := (r 4 - 32#64, 32)) (S := (r 4 - 65544#64, 65544))
    (taken_part site.taken most) (fun f mem => (site.off f mem).mono_right most) site.view stores
      same part
  have back : readLE mid (r 4) 8 = readLE m (r 4) 8 := by x_fact
  have below : w 4 - 65512#64 = r 4 - 65544#64 := by rw [w4, BitVec.sub_sub]; rfl
  have low : Part (r 4 - 65544#64, 65512) (r 4 - 65544#64, 65544) := by region
  refine leads_fetch (fetch.frozen later) same (site.next stores same (part.trans most)
    (by rwa [w4, ret]) df (by rw [w4]; region) (by rw [below]; region) (by rw [below]; region) w7
      w6) keep ?_
  intro q g out F' q4 kept' df still step grown view shown
  rw [below, w7] at step
  rw [w7] at view
  rw [w4, ret]
  have copy : Copy mid out (r 4 - 16#64) (r 4 - 16#64) 24 :=
    step.copy (taken_part (now.step.owned site.taken site.off) frame) fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (now.grown.apart (n := 65552) site.taken site.off q mem).mono_right frame
      · obtain rfl := List.mem_singleton.mp mem
        region
  have guardCopy := fixed_copy (p := user p) still guardFixed
  exact k q g out F' (by x_fact) (fun k mem => (kept' k mem).trans (kept k mem)) df
    (now.access step still grown view (by simpa using low)) (by x_fact) (by x_fact) shown

end BtcLean.Impl.ISA.X86.Chain
