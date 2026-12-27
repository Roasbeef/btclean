import BtcLean.Impl.ISA.X86.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.FetchCoin

/-!
# Core's `CCoinsViewCache::AccessCoin` on x86-64

The function returns the coin of the entry that `FetchCoin` finds. It returns the
static object `coinEmpty` when there is no entry.

Checked claims:

* `accessesCoins`: the machine code of `AccessCoin` gives the coin that the view stands
  for when `FetchCoin` gives its entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {m₀ : Memory}

set_option maxRecDepth 65536 in
/-- `AccessCoin` works when `FetchCoin` does. -/
theorem accessesCoins (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m₀)
    (fetch : FetchesCoins V lib fs m₀) : AccessesCoins V lib fs m₀ := by
  intro r f coins F o m later site
  have link := site.link
  have df := site.df
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := (code.frozen later) .accessCoin
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 32#64, 32)] m mid ∧
    readLE mid (r 4 - 32#64) 8 = 6952765#64 ∧
      readLE mid (r 4 - 16#64) 8 = readLE mid (fs + 40#64) 8)
        ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, sg⟩
  refine leads_fetched host fetch later site stores ret (by x_side) sg (by x_fact) (by x_fact)
    (by x_fact) (by x_fact) (by x_fact) ?_
  clear stores ret sg code'
  intro q g out F' q4 kept df now sg back shown
  have code' := (code.frozen (later.trans now.same)) .accessCoin
  replace now := fun _ : Unit => now
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (now ()).step.keeps
    ⟨(now ()).step.less (fun _ => V.room_less) (by omega), F', (now ()).grown, (now ()).view, ?_⟩
  simp only [↓readPut]
  rcases shown with ⟨zero, none⟩ | ⟨some, coin⟩
  · rw [ite_eq_left zero, none]
    exact V.empty (now ()).view
  · rw [ite_eq_right some]
    exact coin

end BtcLean.Impl.ISA.X86.Chain
