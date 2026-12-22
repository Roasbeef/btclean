import RattleTruncatedEvalSelected
import BtcLean.Impl.ISA.X86.VerifyFullTruncated

/-!
  # The failed Core reader with the full unlocking allocation

  The separate unlocking buffer covers the complete base-script
  bound. Failure of its first token precedes every use of the
  locking script or witness by the interpreter.

  Checked claims:
  * Both scripts may contain up to 10,000 bytes. The checked reader
    reaches the same failed test at EvalScript+533.
  * From that state both processors report error 15 and execute both
    returns in 54 cycles with the same restored caller.
  * The selected spend also fails the independent scriptCheck.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Core.FullUnlock (src install)
open Core.Legacy (image)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {tail : List UInt8} {op : UInt8}

/-- The selected transaction, spent output and witness projection
supply the reached reader test. Its 54 processor cycles give the same
checked result as the full caller, including the physical error slot. -/
def FullTruncatedOutcome (flags : Script.Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (out : State) : Prop :=
  let sig := input.scriptSig.code.val
  let base := flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty []
    coin.output.scriptPubKey.code.val
  Full.Outcome flags tx i input coin out ∧
  ∃ entry test failed guard,
    TruncatedEvalRun flags (install base sig) src sig entry test failed guard out ∧
    TruncatedEvalCycles flags test failed out

/-- Every selected transaction fitting the argument layout with
a truncated first token reaches the physical error store and both
returns, for any bounded locking script and any witness. -/
theorem core_full_truncated (flags : Script.Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000) (bad : Script.Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    ∃ out, FullTruncatedOutcome flags tx i input coin out := by
  obtain ⟨_, loaded, pointer, witness, path, _⟩ :=
    Full.truncated flags limits selected sig short bad small
  let supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have ctx := Full.context short small
  have link := (Full.original short small).2
  have safe := (Full.unlocking short small).reader.key.2.1
  obtain ⟨entry, test, failed, guard, out, run, checked⟩ :=
    retire_truncated_eval path ctx link safe
  obtain ⟨last, trace, ret, step⟩ := checked.checked
  obtain ⟨pc, tls, saved, no, status, _⟩ := checked.readback
  have reported := status (by change (0x4000 : BitVec 64) ≠ 0; decide)
  exact ⟨out, ⟨loaded, pointer, witness, checked, ⟨last, out, trace, ret, step, rfl⟩,
    pc, tls, saved, no, reported⟩, entry, test, failed, guard, run, run.observe reported⟩

/-- For the selected input and spent output of a transaction within
the block weight limit, scriptCheck rejects the first read failure
and the two processor returns give the same failure at the caller. -/
theorem core_full_truncated_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000) (bad : Script.Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    Script.scriptCheck flags coins i tx = false ∧
    ∃ out, FullTruncatedOutcome flags tx i input coin out := by
  refine ⟨?_, core_full_truncated flags (Spend.TxLimits.of_weight weight member)
    selected sig short bad small⟩
  exact Spend.scriptCheck_badUnlock flags ordered selected spent sig
    (show Spend.FirstFailure op tail 15 from .inl ⟨bad, rfl⟩) (by rwa [← sig])

#assert_axioms FullTruncatedOutcome
#assert_axioms core_full_truncated
#assert_axioms core_full_truncated_of_weight

end BtcLean.Impl.ISA.X86.Rattle
