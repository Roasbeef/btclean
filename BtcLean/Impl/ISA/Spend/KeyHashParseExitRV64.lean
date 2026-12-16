import BtcLean.Impl.ISA.Spend.KeyHashFailedParseRV64

/-!
  # The btcd RV64 public return after parser rejection

  Instantiate the private scratch memories on the path through the
  two pushes, comparison, parser calls and error construction. The
  parser control flow decides whether a signature reply is needed.

  Checked claims:
  * The selected CHECKSIG path reaches a concrete final instruction.
  * The public call returns error 10 and its nil test gives the verdict.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (CheckedStep fetch)
open BtcLean.Impl.ISA.RV64.Execute (ViaErrors PushReturned)
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {verdict : Bool}

/-- The actual CHECKSIG step leads through error handling and the
decoded return instruction to the selected Execute observation. -/
def RVParseExit (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (verdict : Bool) (final : State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  ∃ a e f result before,
    SigStep m i sig hash a e f result ∧
    ViaErrors permissions (prior 5) (prior 5) respond result before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before final ∧
    PushReturned live m old (window 0) 0x5000 0x6000 0 false final ∧
    (final.regs 10 == 0) = verdict

private theorem parserWitnessRV64 {t out : State} {method : UInt8}
    {post : State → Prop} (parsed : Parsed t out method signature key post) :
    ∃ v, post v := by
  let scratch : Memory := fun _ => 0
  obtain ⟨_, _, _, _, _, _, branch⟩ := parsed.2 scratch
  split at branch
  · obtain ⟨_, _, _, _, sign⟩ := branch
    obtain ⟨v, _, done⟩ := sign scratch
    exact ⟨v, done⟩
  exact ⟨_, branch.2.2⟩

/-- The admitted parser and error responses include a complete
execution with the same nil-test result in the return register. -/
theorem RVParseRejects.witness (run : RVParseRejects tx i input hash signature key verdict) :
    ∃ final, RVParseExit tx i input hash verdict final ∧ (final.regs 10 == 0) = verdict := by
  let scratch : Memory := fun _ => 0
  obtain ⟨_, _, _, _, _, _, _, _, _, first⟩ := run
  obtain ⟨_, _, _, _, _, second⟩ := first scratch
  obtain ⟨_, _, _, _, _, third⟩ := second scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ready⟩ := third scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, equal⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, call⟩ := equal scratch scratch
  obtain ⟨_, _, _, _, _, _, parsed⟩ := call
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, issue⟩ := parserWitnessRV64 parsed
  obtain ⟨_, _, _, e, f, result, before, final, _, _, _, _, step, via, ret, last,
    status, observed⟩ := issue scratch scratch
  exact ⟨final, ⟨_, e, f, result, before, step, via, ret, last, status, observed⟩, observed⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
