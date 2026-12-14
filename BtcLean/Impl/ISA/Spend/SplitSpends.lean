import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.Spend.Payload
import BtcLean.Impl.ISA.RV64.EngineWitnessSplit
import BtcLean.Impl.ISA.X86.EngineWitnessSplit

/-!
  # Two linked btcd returns for one push in each script

  The selected input supplies one nonempty unlocking push. The spent
  output supplies a separate nonempty locking push. Both concrete
  callers use zero flags, the same input index and their own linked
  images and deterministic runtime responses.

  Checked claims:
  * The locking payload determines the independent verdict.
  * Both constructor and execution runs reach the corresponding return.
  * The block weight limit suffices for the selected input layout.
-/

namespace BtcLean.Impl.ISA.Spend.SplitFixture

open RV64.EngineWitness (old live)
open Tokenizer (word)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first op : UInt8} {rest tail : List UInt8} {left token : Script.Token}

/-- Both linked constructors receive the selected scriptSig and locking
slice. Their returned engines execute both scripts with the same verdict. -/
def Runs (i count : Nat) (sig pk : List UInt8) (verdict : Bool) : Prop :=
  RV64.Execute.SplitPushRun RV64.EngineWitness.permissions live RV64.EngineWitness.respond
    (RV64.EngineWitness.Split.memory i count sig pk) (RV64.EngineWitness.Split.regs i pk)
    old 0xc000 (word sig.length) (word sig.length) 0x5000 verdict ∧
  X86.Execute.SplitPushRun X86.EngineWitness.permissions live X86.EngineWitness.respond
    (X86.EngineWitness.Split.memory i count sig pk) (X86.EngineWitness.Split.regs i pk)
    .unknown old 0 0xc000 (word sig.length) (word sig.length) 0x5000 verdict

/-- For every selected input in the layout, both checked returns agree
with the truth of the locking payload under the zero-flag Script check. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      Runs i tx.body.inputs.val.length (first :: rest) (op :: tail)
        (Script.scriptCheck .none coins i tx) := by
  have unlocks := PushSequence.cons unlock nonempty limit .nil
  have locks := PushSequence.cons lock pos bound .nil
  have a := payloadLength unlock limit
  have b := payloadLength lock bound
  refine ⟨?_, RV64.EngineWitness.Split.agrees .none ordered selected spent sig pk unlocks locks
    a b (.inl rfl) fit, X86.EngineWitness.Split.agrees .none ordered selected spent sig pk
      unlocks locks a b (.inl rfl) fit⟩
  rw [scriptCheck_splitPush .none ordered selected spent sig pk unlocks locks a b]
  simp [Script.Flags.none]

/-- Membership in a block within the weight limit supplies the input
count bound for both concrete runs at any selected input. -/
theorem agree_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    Runs i tx.body.inputs.val.length (first :: rest) (op :: tail)
      (Script.scriptCheck .none coins i tx) :=
  (agree (SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    unlock nonempty limit lock pos bound).2

end BtcLean.Impl.ISA.Spend.SplitFixture
