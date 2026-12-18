import SailExecuteKeyIssueThrough

/-!
  # Every failed parse has a paired zero-result witness

  The key-failure branch and signature-failure branch both
  reach the classifier after the actual linked allocation. The
  same handler preserves the caller and observes zero.

  Checked claims:
  * Each assignment of all nine scratch memories has a paired
      result with the underlying parser and response history.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P : State → Prop}

/-- This execution starts from the selected two pushes and carries
the same classifier result through to the handler's test. -/
def IssueRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third left right keyScratch sigScratch scratch temp : Memory)
    (method : UInt8) (e : State) : Prop :=
  ∃ z r v q p, RouteRun tx coins i input coin h signature key
      first second third left right keyScratch sigScratch z r method ∧
    RouteView z r tx.body i h signature key method ∧ z.regs 13 ≠ 0 ∧
    IssuePath signature z r scratch temp v q p e

/-- The common result test sees a false bit, the original handler
arguments and the saved dispatch link. -/
def IssueWords (signature : Script.Token) (e : State) : Prop :=
  e.pc = btcdRV64OpcodeCheckSigBase + 2054 ∧
  e.regs 10 = 0 ∧ e.regs 13 = btcdRV64ErrorStringITabBase ∧
  e.regs 16 = EngineWitness.window 0 ∧ e.regs 11 = word signature.data.length ∧
  readLE e.mem (e.regs 2) 8 = btcdRV64DispatchOpcodeBase + 2760

/-- On either parser failure, every scratch assignment reaches the
negative result with the original method and the same continuation. -/
theorem ThroughIssue.witness
    (run : ThroughIssue tx coins i input coin h signature key P)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false)
    (first second third left right keyScratch sigScratch scratch temp : Memory) :
    ∃ method e, IssueRun tx coins i input coin h signature key
        first second third left right keyScratch sigScratch scratch temp method e ∧
      signature.data.getLast? = some method ∧ IssueWords signature e ∧ P e := by
  obtain ⟨z, r, method, start, view, issues⟩ :=
    ThroughRoute.witness run first second third left right keyScratch sigScratch
  have bad : z.regs 13 ≠ 0 := by
    intro tag
    obtain ⟨left, right⟩ := view.accepted.mp tag
    simp only [left, right, Bool.true_eq_false, or_self] at failed
  obtain ⟨v, q, p, e, path, next⟩ := issues bad scratch temp
  have result := path.skip
  refine ⟨method, e, ⟨z, r, v, q, p, start, view, bad, path⟩, view.last,
    ⟨result.pc, result.result.1, result.result.2, result.args.1, result.args.2, ?_⟩, next⟩
  rw [result.top.1]
  exact result.link

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughIssue.witness

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
