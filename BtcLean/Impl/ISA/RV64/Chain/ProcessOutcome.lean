import BtcLean.Impl.ISA.RV64.Chain.ChainChoice
import BtcLean.Impl.ISA.RV64.Chain.ContextGiven
import BtcLean.Impl.ISA.RV64.Chain.Go.OrphanView
import BtcLean.Impl.ISA.RV64.Chain.SanityVerdict

/-!
  # What btcd's ProcessBlock does with a block

  Checked claims:
  * `ProcessOutcome.less`: the number of coins in the cache does not matter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus
open Go

/-- The function gets the block `B` with the structure at `x`. The database has the blocks of `c`,
the index has the headers `T`, and the orphan pool has the blocks `P`. A list `bs` with
`behind bs` has the blocks up to the parent of `B`. The clock shows one of the `times`. The
second result is `orphan` and the type of the error is `error`. At the end the blocks are those of
the last three arguments. -/
inductive ProcessOutcome (C : CoinView) (times : Nat → Prop) (c : CoinState)
    (T : Hash256 → List BlockHeader) (P : Orphans) (x : Word) (B : BtcLean.Block)
    (behind : List BtcLean.Block → Prop) : (orphan error : Word) → CoinState →
      (Hash256 → List BlockHeader) → Orphans → Prop where
  /-- The database or the orphan pool has the block. -/
  | known {i : Nat} (few : i ≤ c.count)
      (old : c.stored B.header.hash ≠ none ∨ P B.header.hash ≠ none) :
      ProcessOutcome C times c T P x B behind 0#64 ruleErrorTable { c with count := i } T P
  /-- The block is not valid on its own. -/
  | invalid {i : Nat} {error : Option Nat} (few : i ≤ c.count)
      (verdict : SanityVerdict C.pow.powLimit B.header true times error)
      (bad : ¬(error = none ∧ BodyChecked B)) :
      ProcessOutcome C times c T P x B behind 0#64 ruleErrorTable { c with count := i } T P
  /-- The parent is not known, and the block is a new orphan. The pool may drop other blocks. -/
  | orphan {i : Nat} {P' : Orphans} (few : i ≤ c.count)
      (verdict : SanityVerdict C.pow.powLimit B.header true times none) (body : BodyChecked B)
      (none : c.stored B.header.prevBlockHash = none) (here : P' B.header.hash = some (x, B))
      (others : ∀ K e, P' K = some e → K = B.header.hash ∨ P K = some e) :
      ProcessOutcome C times c T P x B behind 1#64 0#64 { c with count := i } T P'
  /-- A block before it is not valid, or the block is not valid behind them. -/
  | refused {i : Nat} {bs : List BtcLean.Block} (few : i ≤ c.count) (chain : behind bs)
      (verdict : SanityVerdict C.pow.powLimit B.header true times none) (body : BodyChecked B)
      (bad : Refuted C bs ∨ ContextAnswer C (C.after bs) B (fun _ _ => true) (· = .none)
        ruleErrorTable) :
      ProcessOutcome C times c T P x B behind 0#64 ruleErrorTable { c with count := i } T P
  /-- The database has got the block. There is an error only if the function has then refused a
  block of the new chain. -/
  | joined {bs : List BtcLean.Block} {error : Word} {c' : CoinState}
      {T' : Hash256 → List BlockHeader} (chain : behind bs)
      (verdict : SanityVerdict C.pow.powLimit B.header true times none)
      (passes : BlockPasses C.pow C.params (C.after bs) B)
      (stored : c'.stored = Function.update c.stored B.header.hash (some B))
      (head : T' B.header.hash = (C.after (B :: bs)).headers)
      (heads : ∀ K ≠ B.header.hash, T' K = T K)
      (best : c'.chain = c.chain ∨ c'.chain = B :: bs)
      (answer : error = 0#64 ∨ error = ruleErrorTable ∧ Refuted C (B :: bs)) :
      ProcessOutcome C times c T P x B behind 0#64 error c' T' P

variable {C : CoinView} {times : Nat → Prop} {c c' : CoinState}
  {T T' : Hash256 → List BlockHeader} {P P' : Orphans} {x r e : Word} {B : BtcLean.Block}
  {behind : List BtcLean.Block → Prop} {i : Nat}

/-- The number of coins in the cache does not matter. -/
theorem ProcessOutcome.less (few : i ≤ c.count)
    (h : ProcessOutcome C times { c with count := i } T P x B behind r e c' T' P') :
    ProcessOutcome C times c T P x B behind r e c' T' P' := by
  cases h with
  | known le old => exact .known (le.trans few) old
  | invalid le verdict bad => exact .invalid (le.trans few) verdict bad
  | orphan le verdict body none here others =>
    exact .orphan (le.trans few) verdict body none here others
  | refused le chain verdict body bad => exact .refused (le.trans few) chain verdict body bad
  | joined chain verdict passes stored head heads best answer =>
    exact .joined chain verdict passes stored head heads best answer

end BtcLean.Impl.ISA.RV64.Chain
