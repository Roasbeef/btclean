import BtcLean.Consensus.HeaderChain.Rule

/-!
  # The decision of btcd's CheckBlockHeaderContext

  The function compares a header with the blocks before it. It checks four rules
  of the consensus model and stops at the first one that the header breaks. A
  flag skips the first three. Afterwards the function compares the block with the
  checkpoints of the chain, which are a policy of the node.

  Checked claims:
  * `ruleCode_eq_none_iff`: no code means that the header meets the rules.
  * `contextVerdict_iff`: no error means that the header meets the rules and that
    no checkpoint forbids it.
  * `contextVerdict_iff_of_none`: without checkpoints, no error means that the
    header meets the rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

/-- The code of the first rule that the header breaks. The codes 8, 5, 43 and 3
are ErrUnexpectedDifficulty, ErrTimeTooOld, ErrTimewarpAttack and
ErrBlockVersionTooOld. -/
def ruleCode (P : HeaderChainParams) (fast : Bool) (ctx : HeaderContext) : Option Nat :=
  if fast = false ∧ (HeaderContext.bitsRule P.requiredBits).check ctx = false then some 8
  else if fast = false ∧ HeaderContext.timeAfterMedianRule.check ctx = false then some 5
  else if fast = false ∧ (HeaderContext.timewarpRule P.pow).check ctx = false then some 43
  else if P.version.versionRule.check ctx = false then some 3
  else none

/-- The code of the error, if there is one. The value of `good` says whether the
block has the hash of a checkpoint at its height, if there is one. The latest
checkpoint that the chain has reached is at one of the heights `last`. The codes
11 and 12 are ErrBadCheckpoint and ErrForkTooOld. -/
inductive ContextVerdict (P : HeaderChainParams) (fast skip : Bool) (ctx : HeaderContext)
    (good : Bool) (last : Option Nat → Prop) : Option Nat → Prop
  /-- The header breaks a rule. -/
  | rule (c : Nat) (bad : ruleCode P fast ctx = some c) :
    ContextVerdict P fast skip ctx good last (some c)
  /-- The caller does not ask for the checkpoints. -/
  | skip (fine : ruleCode P fast ctx = none) (no : skip = true) :
    ContextVerdict P fast skip ctx good last none
  /-- There is a checkpoint with another hash. -/
  | mismatch (fine : ruleCode P fast ctx = none) (yes : skip = false) (bad : good = false) :
    ContextVerdict P fast skip ctx good last (some 11)
  /-- The latest checkpoint decides. -/
  | fork (c : Option Nat) (fine : ruleCode P fast ctx = none) (yes : skip = false)
    (same : good = true) (reached : last c) :
    ContextVerdict P fast skip ctx good last (if ∃ n ∈ c, ctx.height < n then some 12 else none)

variable {P : HeaderChainParams} {fast skip good : Bool} {ctx : HeaderContext}
  {last : Option Nat → Prop}

private theorem check_false {α : Type} {rule : Rule α} {x : α} (bad : ¬rule.Holds x) :
    rule.check x = false :=
  Bool.eq_false_iff.mpr fun fine => bad ((rule.check_iff x).mp fine)

private theorem check_true {α : Type} {rule : Rule α} {x : α} (fine : rule.Holds x) :
    ¬rule.check x = false := by
  rw [(rule.check_iff x).mpr fine]
  decide

/-- The header has the wrong target. -/
theorem ruleCode_bits (bad : ¬(HeaderContext.bitsRule P.requiredBits).Holds ctx) :
    ruleCode P false ctx = some 8 := by
  rw [ruleCode, ite_eq_left ⟨rfl, check_false bad⟩]

/-- The time is not after the median. -/
theorem ruleCode_time (one : (HeaderContext.bitsRule P.requiredBits).Holds ctx)
    (bad : ¬HeaderContext.timeAfterMedianRule.Holds ctx) : ruleCode P false ctx = some 5 := by
  rw [ruleCode, ite_eq_right fun h => check_true one h.2, ite_eq_left ⟨rfl, check_false bad⟩]

/-- The time is too far before that of the last block. -/
theorem ruleCode_warp (one : (HeaderContext.bitsRule P.requiredBits).Holds ctx)
    (two : HeaderContext.timeAfterMedianRule.Holds ctx)
    (bad : ¬(HeaderContext.timewarpRule P.pow).Holds ctx) : ruleCode P false ctx = some 43 := by
  rw [ruleCode, ite_eq_right fun h => check_true one h.2, ite_eq_right fun h => check_true two h.2,
    ite_eq_left ⟨rfl, check_false bad⟩]

/-- The version decides. -/
theorem ruleCode_version (one : (HeaderContext.bitsRule P.requiredBits).Holds ctx)
    (two : HeaderContext.timeAfterMedianRule.Holds ctx)
    (three : (HeaderContext.timewarpRule P.pow).Holds ctx) :
    ruleCode P false ctx = if P.version.versionRule.check ctx = false then some 3 else none := by
  rw [ruleCode, ite_eq_right fun h => check_true one h.2, ite_eq_right fun h => check_true two h.2,
    ite_eq_right fun h => check_true three h.2]

/-- Without the first three rules, only the version decides. -/
theorem ruleCode_fast :
    ruleCode P true ctx = if P.version.versionRule.check ctx = false then some 3 else none := by
  rw [ruleCode, ite_eq_right (by cases ·.1), ite_eq_right (by cases ·.1),
    ite_eq_right (by cases ·.1)]

/-- No code means that the header meets the rules. -/
theorem ruleCode_eq_none_iff :
    ruleCode P fast ctx = none ↔
      (fast = false → (HeaderContext.bitsRule P.requiredBits).Holds ctx ∧
        HeaderContext.timeAfterMedianRule.Holds ctx ∧
          (HeaderContext.timewarpRule P.pow).Holds ctx) ∧ P.version.versionRule.Holds ctx := by
  simp only [← Rule.check_iff]
  rw [ruleCode]
  cases fast <;> cases (HeaderContext.bitsRule P.requiredBits).check ctx <;>
    cases HeaderContext.timeAfterMedianRule.check ctx <;>
      cases (HeaderContext.timewarpRule P.pow).check ctx <;>
        cases P.version.versionRule.check ctx <;> simp

/-- With all checks, no code means that the header meets the chain rule and the
rule against time warps. -/
theorem ruleCode_eq_none_iff_rules :
    ruleCode P false ctx = none ↔ (HeaderContext.chainRule P.requiredBits P.version).Holds ctx ∧
      (HeaderContext.timewarpRule P.pow).Holds ctx := by
  rw [ruleCode_eq_none_iff, HeaderContext.chainRule_holds_iff]
  constructor
  · rintro ⟨rules, version⟩
    obtain ⟨bits, time, warp⟩ := rules rfl
    exact ⟨⟨bits, time, version⟩, warp⟩
  · rintro ⟨⟨bits, time, version⟩, warp⟩
    exact ⟨fun _ => ⟨bits, time, warp⟩, version⟩

/-- No error means that the header meets the rules and that no checkpoint forbids
it. -/
theorem contextVerdict_iff :
    ContextVerdict P false false ctx good last none ↔
      ((HeaderContext.chainRule P.requiredBits P.version).Holds ctx ∧
        (HeaderContext.timewarpRule P.pow).Holds ctx) ∧
      good = true ∧ ∃ c, last c ∧ ∀ n ∈ c, n ≤ ctx.height := by
  rw [← ruleCode_eq_none_iff_rules]
  constructor
  · intro verdict
    generalize eq : (none : Option Nat) = e at verdict
    cases verdict with
    | rule c bad => cases eq
    | skip fine no => cases no
    | mismatch fine yes bad => cases eq
    | fork c fine yes same reached =>
      refine ⟨fine.trans eq, same, c, reached, fun n mem => not_lt.mp fun less => ?_⟩
      rw [ite_eq_left ⟨n, mem, less⟩] at eq
      cases eq
  · rintro ⟨fine, same, c, reached, high⟩
    have := ContextVerdict.fork (skip := false) (last := last) c fine rfl same reached
    rwa [ite_eq_right fun ⟨n, mem, less⟩ => absurd (high n mem) (not_le.mpr less)] at this

/-- Without checkpoints, no error means that the header meets the rules. -/
theorem contextVerdict_iff_of_none :
    ContextVerdict P false false ctx true (· = none) none ↔
      (HeaderContext.chainRule P.requiredBits P.version).Holds ctx ∧
        (HeaderContext.timewarpRule P.pow).Holds ctx := by
  rw [contextVerdict_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl, none, rfl, fun n mem => by cases mem⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
