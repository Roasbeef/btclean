import SailVerifyTruncatedFills
import SailVerifyKeyHashEnter
import BtcLean.Impl.ISA.RV64.VerifyTruncatedOutcome

/-!
  # The selected RV64 VerifyScript rejection through RET in Sail

  The linked images share the caller's original transaction and witness
  memory. Its two resolved memset calls clear the first execution record.
  No other service is needed when the first scriptSig read fails.

  Checked claims:
  * The paired and checked paths start at the selected public verifier
    entry and reach the same returned state after exactly two fills.
  * A truncated initial push in the 3,840-byte page returns false and
    error 15 for a selected P2PKH spend. The caller's registers and
    protected memory survive and the verdict agrees with scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open VerifyWitness (sp)
open VerifySequencePool (permissions Images)
open VerifySplitFixture.Flagged
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {op : UInt8} {tail hash : List UInt8} {block : BtcLean.Block}

/-- The selected caller's checked rejection and paired return share
the entry memory, registers, fill destinations and final machine state. -/
def PairedOutcome (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (result : State) : Prop :=
  let m := initial (image tx.body i coin) (tx.inputWitness i).isEmpty
    input.scriptSig.code.val coin.output.scriptPubKey.code.val
  TruncatedOutcome flags tx i input coin result ∧
    ReturnsAfter (· = result) [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, registers flags, m⟩

/-- The selected caller's original checked return determines a matching
Sail execution with the same two resolved zero fills and result. -/
theorem liftRun {flags : Flags} {result : State}
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (checked : TruncatedOutcome flags tx i input coin result) :
    PairedOutcome flags tx i input coin result := by
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  have text : Loaded permissions Images
      (initial raw empty input.scriptSig.code.val coin.output.scriptPubKey.code.val) :=
    CoreKeyHash.installed (sig := input.scriptSig.code.val) small
  refine ⟨checked, ?_⟩
  obtain ⟨_, _, _, _, _, ⟨s, calls, ret⟩, _⟩ := checked
  exact paired text calls ret

/-- The paired public caller rejects the selected truncated unlocking
push with error 15, restores the caller and agrees with scriptCheck. -/
theorem agree_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (bad : Script.Token.read op tail = none) (bound : (op :: tail).length ≤ 3840)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Script.scriptCheck flags coins i tx = false ∧
      ∃ result, PairedOutcome flags tx i input coin result ∧
        result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
        result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 15 ∧
        (result.regs 10 != 0) = Script.scriptCheck flags coins i tx := by
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [lock, Spend.keyHashLength size]
    decide
  obtain ⟨result, checked, pc, restored, no, status, verdict⟩ :=
    existsTruncatedReturn_of_weight flags weight member ordered selected spent sig bad bound
      lock size
  refine ⟨?_, result, liftRun small checked, pc, restored, no, status, verdict⟩
  rw [← verdict, no]
  rfl

set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated.liftRun
set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated.agree_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated
