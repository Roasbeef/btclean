import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.Spend.Payload
import BtcLean.Impl.ISA.RV64.EngineWitnessDup
import BtcLean.Impl.ISA.X86.EngineWitnessDup

/-!
  # Two linked btcd returns for a selected push and OP_DUP

  The two zero-flag callers use the same selected input and spent
  output. Each installs its own linked images, uses the existing
  deterministic allocation and conversion responses, and invokes
  Execute on the returned engine.

  Checked claims:
  * The independent verdict is the truth of the unlocking payload.
  * Both linked returns agree with that verdict.
  * The block weight bound suffices for both pointer arrays.
-/

namespace BtcLean.Impl.ISA.Spend.DupFixture

open RV64.EngineWitness (old live)
open Tokenizer (word)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first : UInt8} {rest : List UInt8} {token : Script.Token}

/-- Both linked constructors receive the selected scriptSig and locking
slice. Their returned engines execute both scripts with the same verdict. -/
def Runs (i count : Nat) (sig : List UInt8) (verdict : Bool) : Prop :=
  RV64.Execute.SplitPushRun RV64.EngineWitness.permissions live RV64.EngineWitness.respond
    (RV64.EngineWitness.Dup.memory i count sig) (RV64.EngineWitness.Split.regs i [118])
    old 0xc000 (word sig.length) (word sig.length) 0x5000 verdict ∧
  X86.Execute.SplitPushRun X86.EngineWitness.permissions live X86.EngineWitness.respond
    (X86.EngineWitness.Dup.memory i count sig) (X86.EngineWitness.Split.regs i [118])
    .unknown old 0 0xc000 (word sig.length) (word sig.length) 0x5000 verdict

/-- For any selected input in the layout, OP_DUP yields the truth
of its unlocking payload and both checked callers return that result. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (token, []))
    (nonempty : 0 < token.data.length) (limit : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      Runs i tx.body.inputs.val.length (first :: rest)
        (Script.scriptCheck .none coins i tx) := by
  have seq := PushSequence.cons unlock nonempty limit .nil
  have small := payloadLength unlock limit
  refine ⟨?_, RV64.EngineWitness.Dup.agrees .none ordered selected spent sig pk seq small
    (.inl rfl) fit, X86.EngineWitness.Dup.agrees .none ordered selected spent sig pk seq
      small (.inl rfl) fit⟩
  rw [scriptCheck_dup .none ordered selected spent sig pk seq small (by simp)]
  simp [Script.Flags.none, pushTruth]

/-- Membership in a block within the weight limit supplies the input
count bound for both concrete runs at any selected input. -/
theorem agree_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (token, []))
    (nonempty : 0 < token.data.length) (limit : token.data.length ≤ 520) :
    Runs i tx.body.inputs.val.length (first :: rest)
      (Script.scriptCheck .none coins i tx) :=
  (agree (SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    unlock nonempty limit).2

end BtcLean.Impl.ISA.Spend.DupFixture
