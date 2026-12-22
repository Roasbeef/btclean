import BtcLean.Impl.ISA.RV64.EngineWitnessFlagTerminal

/-!
  # The RV64 public return after a parser failure

  The named final state is the state after the decoded return.
  The error and public verdict belong to that same caller.

  Checked claims:
  * A parser failure returns the measured error at the public caller.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The final instruction of a parse error path returns the checked
error through the original Execute frame. -/
def ParseErrorObserved (m : Memory) (last t : State) (ok : Bool) : Prop :=
  ∃ before, ViaErrors permissions (prior 5) (prior 5) respond last before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before t ∧
    PushReturned live m old (window 0) 0x5000 0x6000 0 false t ∧
    (t.regs 10 == 0) = ok

/-- Every parse error supplies its caller, return instruction and
Execute verdict. -/
theorem ParseErrorReturn.observe {last : State} {ok : Bool}
    (run : ParseErrorReturn m last ok) :
    ∃ t, ParseErrorObserved m last t ok ∧ t.pc = 0x5000 ∧ (t.regs 10 == 0) = ok := by
  obtain ⟨before, t, trace, decoded, step, back, bit⟩ := run
  exact ⟨t, ⟨before, trace, decoded, step, back, bit⟩, back.1, bit⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
