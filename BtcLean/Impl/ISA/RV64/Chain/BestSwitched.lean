import BtcLean.Impl.ISA.RV64.Chain.BestAfter
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyPlus
import BtcLean.Impl.ISA.RV64.Chain.MoreLoaded
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath
import BtcLean.Impl.ISA.RV64.Chain.SwitchFlags

/-!
  # The result of btcd's connectBestChain for another branch with more work
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Go

/-- The function has started at the memory `m` with the registers `u`. The best chain has the
headers `l` and the tip `t`. The node in X11 is `n` nodes above the fork. The blocks `ys` come
behind the blocks `F` of the fork. The function has loaded at most `T` blocks and coins. -/
inductive BestSwitched (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (s : BestStore) (t : Word)
    (l : List BlockHeader) (W : Word → Word) (c : CoinState) (ys F : List BtcLean.Block)
    (n T : Nat) (q : Nat → Word) (heap : Memory) : Prop
  /-- A node below the new block is known to be invalid. The function marks the nodes above it,
  and the best chain stays the same. The function returns no error. -/
  | invalid (j : Nat) (low : j = 1 ∨ j < n) (known : W (back S (u 11) j) &&& 12#64 ≠ 0#64)
      (yes : q 10 = 1#64) (nil : q 11 = 0#64) (hs cs : List (Word × Nat))
      (after : BestAfter G V C S m heap old (u 10) i v
        { s with marks := hs, dirty := ∅, coins := cs } t l (raise W (climb S (u 11) j) 8#64)
        { c with view := none, inputs := none })
  /-- The function checkConnectBlock accepts all blocks of the branch, or they are known to be
  valid. The new block is the tip of the best chain. -/
  | switched (clean : ∀ j, j = 1 ∨ j < n → W (back S (u 11) j) &&& 12#64 = 0#64)
      (passing : Passing C ys F n)
      (exist : ∀ (j : Nat) (B : BtcLean.Block), ys[j]? = some B →
        C.exist (C.after ((ys.take j).reverse ++ F)) B)
      (yes : q 10 = 1#64) (nil : q 11 = 0#64) (s' : BestStore) (c' : CoinState)
      (status : s'.status = s.status) (dirty : s'.dirty = ∅) (chain : c'.chain = ys.reverse ++ F)
      (stored : c'.stored = c.stored) (blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n)
      (settled : c'.ahead = none) (count : c'.count ≤ T)
      (after : BestAfter G V C S m heap old (u 10) i v s' (u 11)
        (C.after (ys.reverse ++ F)).headers (raise W (climb S (u 11) n) 2#64) c')
  /-- The function checkConnectBlock refuses a block of the branch. The best chain stays the
  same, and the status of the nodes says so. -/
  | refused (clean : ∀ j, j = 1 ∨ j < n → W (back S (u 11) j) &&& 12#64 = 0#64) (k : Nat)
      (x : Word) (B : BtcLean.Block) (here : (climb S (u 11) n)[k]? = some x)
      (block : ys[k]? = some B) (passing : Passing C ys F k)
      (refuse : ¬C.accepts (C.after ((ys.take k).reverse ++ F)) B)
      (no : q 10 = 0#64) (error : q 11 = ruleErrorTable) (s' : BestStore) (c' : CoinState)
      (status : s'.status = s.status) (dirty : s'.dirty = ∅) (more : MoreLoaded c c')
      (view : c'.view = none ∧ c'.inputs = none) (count : c'.count ≤ T)
      (after : BestAfter G V C S m heap old (u 10) i v s' t l
        (Chain.refuse W (climb S (u 11) n) k x) c')
  /-- The coin cache misses a coin for a block of the branch. Nothing else is claimed. -/
  | missing (clean : ∀ j, j = 1 ∨ j < n → W (back S (u 11) j) &&& 12#64 = 0#64)
      (passing : Passing C ys F n) (k : Nat) (B : BtcLean.Block) (block : ys[k]? = some B)
      (missing : ¬C.exist (C.after ((ys.take k).reverse ++ F)) B) (no : q 10 = 0#64)
      (some : q 11 ≠ 0#64) (other : q 11 ≠ ruleErrorTable)

end BtcLean.Impl.ISA.RV64.Chain
