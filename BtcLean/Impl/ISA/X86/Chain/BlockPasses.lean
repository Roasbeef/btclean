import BtcLean.Impl.ISA.RV64.Chain.BlockPasses
import BtcLean.Impl.ISA.X86.Chain.BlockContextOutcome

/-!
  # The two checks of btcd decide the structure of a block on x86-64

  btcd calls checkBlockSanity and checkBlockContext before it looks at a coin. The module for
  RV64 connects the rules `BlockPasses` of both functions with the rules `BlockStructure` of
  the consensus model. These rules do not depend on the machine. Here the answers are those of
  the binary for x86-64.

  Checked claims:
  * `passes_of_answers`: two answers nil mean that the block passes.
  * `answers_of_passes`: a block that passes gets the answer nil from both functions, if its
    time is not in the future and there are no checkpoints.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain hiding BlockContextOutcome
open BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

variable {pow : PowParams} {params : ChainParams} {s : ChainState} {b : BtcLean.Block}

variable {times : Nat → Prop} {error : Option Nat} {first second : Word} {good : Bool}
  {last : Option Nat → Prop} {kept : Prop}

/-- Two answers nil mean that the block passes. -/
theorem passes_of_answers
    (sanity : SanityVerdict pow.powLimit b.header true times error)
    (one : Verdict (error = none ∧ BodyChecked b) first) (nil : first = 0#64)
    (two : BlockContextOutcome (ContextVerdict (headerParams pow params) false false
      (.onTop s.headers b.header) good last) false (BodyContext b s.height
        (lockTimeCutoff params s.height s.headers b.header) params.bip34Height
        params.scriptFlags.segwitHeight) kept second) (nil' : second = 0#64) :
    BlockPasses pow params s b := by
  have table : (0#64 : Word) ≠ ruleErrorTable := by decide
  have fine : error = none ∧ BodyChecked b := by
    by_contra no
    exact table (nil.symm.trans (one.2 no))
  have work : powVerdict pow.powLimit b.header true = none := by
    obtain ⟨none, -⟩ := fine
    cases sanity with
    | pow c bad => cases none
    | time now fine shown => exact fine
  have known : ContextVerdict (headerParams pow params) false false
      (.onTop s.headers b.header) good last none → ruleCode (headerParams pow params) false
        (.onTop s.headers b.header) = none := fun h =>
    ruleCode_eq_none_iff_rules.mpr (contextVerdict_iff.mp h).1
  cases two with
  | header code bad eq => exact absurd (nil'.symm.trans eq) table
  | skip fine quick nil => cases quick
  | pass ok slow holds new nil => exact ⟨work, fine.2, known ok, holds⟩
  | fail ok slow breaks eq => exact absurd (nil'.symm.trans eq) table

/-- A block that passes gets the answer nil twice, if it does not come from the future and
there are no checkpoints. -/
theorem answers_of_passes (h : BlockPasses pow params s b)
    (sanity : SanityVerdict pow.powLimit b.header true times error)
    (one : Verdict (error = none ∧ BodyChecked b) first)
    (two : BlockContextOutcome (ContextVerdict (headerParams pow params) false false
      (.onTop s.headers b.header) true (· = none)) false (BodyContext b s.height
        (lockTimeCutoff params s.height s.headers b.header) params.bip34Height
        params.scriptFlags.segwitHeight) kept second)
    (soon : ∀ now, times now → futureTimeRule.Holds (now, b.header)) :
    first = 0#64 ∧ second = 0#64 := by
  constructor
  · refine one.1 ⟨?_, h.body⟩
    cases sanity with
    | pow c bad => rw [h.work] at bad; cases bad
    | time now fine shown =>
      exact ite_eq_right ((futureTimeRule_holds_iff _ _).mp (soon now shown))
  · cases two with
    | header code bad eq =>
      generalize same : some code = e at bad
      cases bad with
      | rule c bad => rw [h.header] at bad; cases bad
      | skip _ _ => cases same
      | mismatch _ _ bad => cases bad
      | fork c _ _ _ reached => subst reached; simp at same
    | skip fine quick nil => exact nil
    | pass fine slow holds new nil => exact nil
    | fail fine slow breaks eq => exact absurd h.context breaks

end BtcLean.Impl.ISA.X86.Chain
