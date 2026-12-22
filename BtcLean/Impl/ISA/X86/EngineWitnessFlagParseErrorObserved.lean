import BtcLean.Impl.ISA.X86.EngineWitnessFlagTerminal

/-!
  # The x86-64 public return after a parser failure

  The named final state is the state after the decoded return.
  The error and public verdict belong to that same caller.

  Checked claims:
  * A parser failure returns the measured error at the public caller.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script
open RV64.EngineWitness (prior)
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The final instruction of a parse error path returns the checked
error through the original Execute frame. -/
def ParseErrorObserved (m : Memory) (last t : State) (ok : Bool) : Prop :=
  ∃ before, ViaErrors permissions (prior 5) (prior 5) respond last before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before t ∧
    X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false t ∧
    (t.regs 0 == 0) = ok

/-- Every parse error supplies its caller, return instruction and
Execute verdict. -/
theorem ParseErrorReturn.observe {last : State} {ok : Bool}
    (run : ParseErrorReturn m last ok) :
    ∃ t, ParseErrorObserved m last t ok ∧ t.pc = 0x5000 ∧ (t.regs 0 == 0) = ok := by
  obtain ⟨before, t, trace, decoded, step, back, bit⟩ := run
  exact ⟨t, ⟨before, trace, decoded, step, back, bit⟩, back.1, bit⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
