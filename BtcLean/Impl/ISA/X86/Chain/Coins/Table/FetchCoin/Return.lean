import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Fetched
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Site

/-!
# What `FetchCoin` returns on x86-64

The function returns the address of the entry for the outpoint, or the null address if no view has
a coin for it.

Checked claims:

* `fetchReturn`: the last part of the function restores the registers.
* `fetchDone`: the same from the move of the address into RAX.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape CoinBase Fetched stackBelow)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The state after the call. -/
abbrev FetchDone (p : Permissions) (H : Heap (UserData p)) (B : CoinBase (user p) H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (k : Nat) (fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64FetchCoinBase, r, f, m, fs⟩ (s.ranges v ++ G ++ [stackBelow (r 4) (k + 112)])
    fun q out => Fetched (user p) H coreAMD64CacheSlots B v coins s w under G o
      (stackBelow (r 4) (k + 112)) m (q 0) out

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs a : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The last part of the function. -/
theorem fetchReturn (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (frame : FetchFrame p lib H fs r u m heap) (value : u 0 = a)
    (done : Fetched (user p) H coreAMD64CacheSlots B v coins s w under G o
      (stackBelow (r 4) (k + 112)) m a heap) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 123#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  obtain ⟨stack, -, -⟩ := site.near
  have link := site.link
  have top := site.top
  have guard := frame.setting.host.guard
  have guardFixed := frame.setting.host.guardFixed
  have u4 := frame.u4
  have df := frame.df
  have back := frame.back
  have s15 := frame.s15
  have s14 := frame.s14
  have s13 := frame.s13
  have s12 := frame.s12
  have s5 := frame.s5
  have s3 := frame.s3
  have sg := frame.sg
  have code' := frame.setting.code .fetchCoin
  x_run code'
  x_run code'
  have keeps : H.Keeps (s.ranges v ++ G ++ [stackBelow (r 4) (k + 112)]) m heap := by
    obtain ⟨z, G', -, step, -⟩ := done
    exact step.through.keeps
  refine handed_back ?_ ?_ ?_ ?_ keeps ?_
  · rfl
  · x_fact
  · x_keeps
  · x_fact
  · have result : ∀ q : Nat → Word, q 0 = a → Fetched (user p) H coreAMD64CacheSlots B v coins s w
        under G o (stackBelow (r 4) (k + 112)) m (q 0) heap := fun q eq => eq ▸ done
    exact result _ (by x_fact)

set_option maxRecDepth 65536 in
/-- The function returns the address that RBP holds. -/
theorem fetchDone (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (frame : FetchFrame p lib H fs r u m heap) (value : u 5 = a)
    (done : Fetched (user p) H coreAMD64CacheSlots B v coins s w under G o
      (stackBelow (r 4) (k + 112)) m a heap) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 120#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  have code' := frame.setting.code .fetchCoin
  x_run code' 123
  refine fetchReturn site (u := ?q) ?frame ?value done
  case frame =>
    refine frame.after .refl (fun _ _ => rfl) ?_ (by x_fact)
    have := frame.df
    simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0)] using this
  case value => x_fact

end BtcLean.Impl.ISA.X86.Chain
