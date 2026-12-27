import BtcLean.Impl.ISA.RV64.Chain.AttachRows
import BtcLean.Impl.ISA.RV64.Chain.HoldRun
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.RV64.Chain.SwitchSlots

/-!
  # The state between two blocks to remove
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Go

/-- reorganizeChain has removed the first `k` blocks of `xs` from the best chain. They come
behind the blocks `F`, and the last one of these is `P`. The view shows the coins behind the
rest. The blocks of the other branch are `ys`. -/
structure RemoveTurn (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (J : VerifyPlace) (n : List (Word × Nat)) (s : BestStore) (back' p t : Word)
    (W : Word → Word) (c : CoinState) (xs ys F : List BtcLean.Block) (P : BtcLean.Block)
    (depth k : Nat) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word) (m : Memory) :
    Prop where
  /-- The function is running. -/
  run : HoldRun G V C S H (switchFrame H.sp J) n s' (back S t k)
    (C.after (xs.drop k ++ F)).headers W c' depth e q m
  /-- The best chain. -/
  chain : c'.chain = xs.drop k ++ F
  /-- The database. -/
  stored : c'.stored = c.stored
  /-- The loaded blocks stay. -/
  blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n
  /-- The coin cache fits to the best chain. -/
  settled : c'.ahead = none
  /-- The view. -/
  view : c'.view = some (p, xs.drop k ++ F)
  /-- The status bytes stay in their places. -/
  status : s'.status = s.status
  /-- The database has all nodes behind the first removal. -/
  clean : k ≠ 0 → s'.dirty = ∅
  /-- Few blocks and coins are loaded. The next block may have been loaded again. -/
  count : ∃ B, (xs ++ [P])[k]? = some B ∧ c'.count ≤ c.count + switchCount (xs.take k) + B.size
  /-- The other blocks to remove, and the coins that they have spent. -/
  old : ∀ (j : Nat) (B : BtcLean.Block), k ≤ j → xs[j]? = some B →
    c'.blocks (readLE m (J.one + BitVec.ofNat 64 (8 * j)) 8) B
        ((xs.drop (j + 1) ++ F).length + 1) ∧
      c'.spent (readLE m (J.two + BitVec.ofNat 64 (24 * j)) 8,
        readLE m (J.two + BitVec.ofNat 64 (24 * j) + 8#64) 8) B
  /-- The blocks to attach. -/
  new : AttachRows J ys F c' m J.ws.length
  /-- The variables of the function. -/
  slots : SwitchSlots H.sp back' H.b p t J m

end BtcLean.Impl.ISA.RV64.Chain
