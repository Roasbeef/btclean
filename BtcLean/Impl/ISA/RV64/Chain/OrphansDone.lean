import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.Orphan
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary

/-!
  # What btcd's processOrphans leaves behind

  Checked claims: none. This module has the statement about the return.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function started in the memory `m` with the coins `c` and the orphans `P`, behind the
block with the hash `H`. The blocks of `es` were in the pool. Its storage was in the ranges `old`.
It returns with the registers `q` and the memory `heap`. -/
structure OrphansDone (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (m : Memory) (old : List (Word × Nat)) (b i v : Word) (c : CoinState) (P : Orphans)
    (es : List Orphan) (H : Hash256) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The state of the BlockChain. -/
  state : ∃ N s' t' c' W' f' T' ms' os' k' P', (∀ r ∈ N, Fresh G m heap [] r) ∧
    (∀ r ∈ ms' ++ os' ++ s'.ranges, Fresh G m heap old r) ∧ Extends S (S.keep heap N) ∧
    BlocksAt G V C (S.keep heap N) heap b i v s' t' c' W' f' T' ms' k' ∧
    O.holds (S.keep heap N) heap b os' P' ∧
    LockAt heap (b + 124#64) 1#64 0xc0000000#64 0#64 ∧
    (∀ K B, c.stored K = some B → c'.stored K = some B) ∧
    (∀ K B, c'.stored K = some B → c.stored K = some B ∨
      ∃ o ∈ es, o.block = B ∧ B.header.hash = K) ∧
    (∀ K e, P' K = some e → P K = some e) ∧
    (q 10 = 0#64 ∧ q 11 = 0#64 ∧
        (∀ K x B, P K = some (x, B) → P' K = none → c'.stored K = some B) ∧
        (∀ K x B, P' K = some (x, B) → B.header.prevBlockHash ≠ H ∧
          ∀ o ∈ es, c'.stored o.block.header.hash = some o.block →
            B.header.prevBlockHash ≠ o.block.header.hash) ∨
      q 10 = ruleErrorTable)

end BtcLean.Impl.ISA.RV64.Chain
