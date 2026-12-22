import SailVerifyTruncated
import BtcLean.Impl.ISA.Spend.FullTruncatedFour

/-!
  # The full-size four-way rejection with the RV64 Core return in Sail

  The external unlocking buffer changes no linked byte. Replay the
  selected verifier from the same registers and memory and retain the
  final state used to compare the four returns.

  Checked claims:
  * All linked images stay loaded after the header and payload writes.
  * The selected return pairs with Sail through exactly two resolved fills.
  * The four-way rejection and the paired trace use the same RV64 result.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.FullTruncated

open BtcLean.Impl.Btcd.RiscV (Memory State readLE)
open SpendImages
open BtcLean.Script (Flags)
open VerifyWitness (sp)
open VerifySequencePool (permissions Images)
open VerifySplitFixture.Flagged (initial registers)
open Core.FullUnlock (span install keep)
open CoreTruncated (ReturnsAfter paired)
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {op : UInt8} {tail sig pk : List UInt8} {block : BtcLean.Block}

/-- The linked instruction images and their fetch certificates survive
both writes to the selected caller memory. -/
theorem installed [Core.CallerMemory (BitVec 64)] (short : sig.length ≤ 10000)
    (small : pk.length ≤ 10000) :
    Loaded permissions Images (VerifySplitFixture.Full.memory sig pk) := by
  intro a code part
  obtain ⟨ex, mapped, cert⟩ := CoreKeyHash.installed (sig := []) small a code part
  refine ⟨ex, (keep _ short).mapped (span ?_) mapped, cert⟩
  cases part <;> decide +kernel

/-- Start the paired trace at the actual verifier with the selected
input and retain the exact order of its two resolved calls. -/
def Paired (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (result : State) : Prop :=
  let base := initial (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty []
    coin.output.scriptPubKey.code.val
  ReturnsAfter (· = result) [sp + 217, sp + 258]
    ⟨coreRV64VerifyScriptBase, registers flags, install base input.scriptSig.code.val⟩

/-- The selected checked return reaches the same final state in Sail. -/
theorem liftRun {flags : Flags} {result : State}
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (checked : VerifySplitFixture.Full.Outcome flags tx i input coin result) :
    Paired flags tx i input coin result := by
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  have text := installed short small
  obtain ⟨_, _, _, _, _, ⟨s, calls, ret⟩, _⟩ := checked
  exact paired text calls ret

/-- Both btcd error interfaces and both Core results match scriptCheck.
The paired RV64 trace through RET uses that very same terminal state. -/
theorem agree_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sigEq : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000) (bad : Script.Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      Spend.Malformed.FourObserved mr mx flags tx i input coin rv x rc xc ∧
      Paired flags tx i input coin rc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨no, rv, x, rc, xc, run, bits⟩ := Spend.Malformed.agree_four_of_weight mr mx flags
    weight member order selected spent sigEq short bad small plain
  exact ⟨no, rv, x, rc, xc, run, liftRun short small run.2.1, bits⟩

set_option linter.hashCommand false in
#assert_axioms installed
set_option linter.hashCommand false in
#assert_axioms liftRun
set_option linter.hashCommand false in
#assert_axioms agree_four_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.FullTruncated
