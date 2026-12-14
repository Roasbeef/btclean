import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceLimit
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceLimit

/-!
  # Both btcd machines on a selected input with locking pushes

  The linked constructors read the same selected input fields
  and the same locking bytes. Each binary has its own code,
  registers and deterministic allocator. All flag bits are zero.

  Checked claims:
  * With an empty scriptSig and one to 1,000 nonempty locking
    pushes, both public returns agree with scriptCheck.
  * At depth 1,001 both linked machines reject.
  * A transaction in a block within the weight limit fits the
    layout without a separate bound on its input count.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceFixture

open RV64.EngineWitness (old live)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {bytes : List UInt8} {tokens : List Script.Token}

/-- The two concrete constructor and execution runs have the given
verdict. The excess case includes the first rejected stack slot. -/
def Runs (i count : Nat) (bytes : List UInt8) (tokens : List Script.Token)
    (verdict : Bool) : Prop :=
  let mr := RV64.EngineWitness.Sequence.memory i count bytes
  let mx := X86.EngineWitness.Sequence.memory i count bytes
  let rr := RV64.EngineWitness.Sequence.regs i bytes
  let rx := X86.EngineWitness.Sequence.regs i bytes
  if tokens.length ≤ 1000 then
    RV64.Execute.PushSequenceRun RV64.EngineWitness.permissions live RV64.EngineWitness.respond
      mr rr old 0 0 0x5000 tokens.length verdict ∧
    X86.Execute.PushSequenceRun X86.EngineWitness.permissions live X86.EngineWitness.respond
      mx rx .unknown old 0 0 0 0x5000 tokens.length verdict
  else
    RV64.Execute.PushOverLimitRun RV64.EngineWitness.permissions live RV64.EngineWitness.respond
      mr rr old 0 0 0x5000 bytes tokens verdict ∧
    X86.Execute.PushOverLimitRun X86.EngineWitness.permissions live X86.EngineWitness.respond
      mx rx .unknown old 0 0 0 0x5000 bytes tokens verdict

/-- With all flag bits off, both linked btcd runs return the selected
input's independent verdict. Up to depth 1,000 the last payload decides
the result. The first excess push always rejects. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    Script.scriptCheck .none coins i tx =
        (decide (tokens.length ≤ 1000) && pushTruth tokens) ∧
      Runs i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) := by
  unfold Runs
  dsimp only
  split
  · rename_i depth
    refine ⟨?_, RV64.EngineWitness.Sequence.agrees .none ordered selected spent sig pk seq
      small depth nonempty rfl fit, X86.EngineWitness.Sequence.agrees .none ordered selected
        spent sig pk seq small depth nonempty rfl fit⟩
    rw [scriptCheck_pushSequence .none ordered selected spent sig pk seq small depth]
    simp [depth, Script.Flags.none]
  · have depth : tokens.length = 1001 := by omega
    refine ⟨?_, RV64.EngineWitness.Sequence.agreesLimit .none ordered selected spent sig pk seq
      small depth fit, X86.EngineWitness.Sequence.agreesLimit .none ordered selected spent sig pk
        seq small depth fit⟩
    rw [scriptCheck_pushSequenceOverLimit .none ordered selected spent sig pk seq small depth]
    simp [depth]

/-- Every transaction in a block within the weight limit admits both
linked runs on the indicated push scripts with all flags off. The input
index can be any position selected in that transaction. -/
theorem agree_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    Runs i tx.body.inputs.val.length bytes tokens (Script.scriptCheck .none coins i tx) :=
  (agree (count_of_weight weight member) ordered selected spent sig pk seq small nonempty limit).2

end BtcLean.Impl.ISA.Spend.SequenceFixture
