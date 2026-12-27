import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectCoins

/-!
  # The result of btcd's connectBestChain for a block on top of the best chain

  Checked claims:
  * `withFlag_valid`: a block with this bit is known to be valid.
  * `withFlag_twice`: the bit for a valid block is set only once.
  * `BestConnected.more`: there may be more blocks and coins.
  * `BestConnected.checked`: the result does not depend on what the check of the block has
    changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {m heap : Memory}
  {old ks : List (Word × Nat)} {u q : Nat → Word} {i v : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {B : BtcLean.Block}

/-- The function has started at the memory `m`. The best chain has the headers `l` and
the tip `t`. The block `B` has the node in X11. -/
inductive BestExtended (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (s : BestStore) (t : Word)
    (l : List BlockHeader) (W : Word → Word) (c : CoinState) (B : BtcLean.Block)
    (q : Nat → Word) (heap : Memory) : Prop
  /-- The function checkConnectBlock refuses the block. The best chain stays the same. -/
  | refused (hs cs : List (Word × Nat)) (n : Nat) (unknown : W (u 11) &&& 2#64 = 0#64)
      (refuse : ¬C.accepts (C.after c.chain) B) (no : q 10 = 0#64) (error : q 11 = ruleErrorTable)
      (le : n ≤ c.count + 4 * B.size)
      (after : BestAfter G V C S m heap old (u 10) i v
        { s with marks := hs, dirty := ∅, coins := cs } t l (withFlag W (u 11) 4#64)
        { c with view := none, inputs := none, count := n })
  /-- The block is known to be valid, or checkConnectBlock accepts it. -/
  | passed (accept : W (u 11) &&& 2#64 ≠ 0#64 ∨ C.accepts (C.after c.chain) B)
      (result : BestConnected G V C S m old u i v s.status l W c B
        (c.count + 4 * B.size) q heap)

/-- A block with this bit is known to be valid. -/
theorem withFlag_valid (W : Word → Word) (x : Word) : withFlag W x 2#64 x &&& 2#64 ≠ 0#64 := by
  rw [withFlag, Function.update_self]
  generalize W x = w
  bv_decide

/-- The bit for a valid block is set only once. -/
theorem withFlag_twice (W : Word → Word) (x b : Word) :
    withFlag (withFlag W x b) x b = withFlag W x b := by
  have same (w : Word) : ((w ||| b) &&& 0xff#64 ||| b) &&& 0xff#64 = (w ||| b) &&& 0xff#64 := by
    bv_decide
  simp only [withFlag, Function.update_self, Function.update_idem, same]

/-- There may be more blocks and coins. -/
theorem BestConnected.more {b b' : Nat} (h : BestConnected G V C S m old u i v ks l W c B b q heap)
    (le : b ≤ b') : BestConnected G V C S m old u i v ks l W c B b' q heap := by
  obtain ⟨p, k, hs, cs, n, exist, yes, nil, le', after⟩ | ⟨exist, no, some, other⟩ := h
  · exact .connected p k hs cs n exist yes nil (le'.trans le) after
  · exact .missing exist no some other

/-- The check of the block changes the view and the status. The result is the same. -/
theorem BestConnected.checked {n b : Nat} {w : Option (Word × List BtcLean.Block)}
    (h : BestConnected G V C S m old u i v ks l (withFlag W (u 11) 2#64)
      { c with view := w, inputs := none, count := n } B b q heap) :
    BestConnected G V C S m old u i v ks l W c B b q heap := by
  obtain ⟨p, k, hs, cs, n', exist, yes, nil, le, after⟩ | ⟨exist, no, some, other⟩ := h
  · rw [withFlag_twice] at after
    exact .connected p k hs cs n' exist yes nil le after
  · exact .missing exist no some other

end BtcLean.Impl.ISA.RV64.Chain
