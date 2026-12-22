import BtcLean.Impl.ISA.RV64.VerifyBadUnlock
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagEntry
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # A truncated first push at the public RV64 VerifyScript return

  The selected transaction, scripts, witness cursors and checker occupy
  the existing split caller. Its unlocking page has 3,840 bytes after
  the first 256 bytes reserved for the object. A failed read skips both
  the locking script and the witness decision.

  Checked claims:
  * The selected P2PKH caller reaches a checked return after the two
    resolved fills, with no further external transitions.
  * The original caller receives false and error 15, in agreement with
    scriptCheck. The saved registers and protected reads survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Verify
open VerifyWitness (sp fill)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (frames access)
open Core.Legacy (image)

set_option maxRecDepth 65536

/-- The selected arguments and witness are loaded in the initial state.
Two resolved fills and a checked return reach the same result, with
the complete rejection frame and the bad opcode status. -/
def TruncatedOutcome (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (result : State) : Prop :=
  let r := registers flags
  let empty := (tx.inputWitness i).isEmpty
  let m := initial (image tx.body i coin) empty input.scriptSig.code.val
    coin.output.scriptPubKey.code.val
  Core.Legacy.Loader.Reads m tx i input coin (r 10) (r 11) (r 14) ∧
    r 13 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    r 12 = Core.SequenceWitness.address ∧ WitnessView permissions m (Verify.selected 0 r) empty ∧
    Loaded permissions m 0 sp (r 15) fill ∧
    (∃ s, Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, r, m⟩ s ∧ Returns permissions s (· = result)) ∧
    LockingRejected 15 sp r m result

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {op : UInt8} {tail hash : List UInt8} {block : BtcLean.Block}

private theorem noDispatch (bad : Script.Token.read op tail = none) (large : 78 < op.toNat) :
    False := by
  have ok := Core.ReadResult.single (p := 0) (tail := tail) large
  rw [Core.ReadResult, Scan.read, bad] at ok
  exact (by decide : (1 : Word) ≠ 0) ok.1

/-- If the first unlocking token is truncated, the linked P2PKH caller
returns false to its saved link with error 15 and the independent
Script verdict for the selected transaction input. -/
theorem existsTruncatedReturn_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (bad : Script.Token.read op tail = none) (bound : (op :: tail).length ≤ 3840)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ result, TruncatedOutcome flags tx i input coin result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 15 ∧
      (result.regs 10 != 0) = Script.scriptCheck flags coins i tx := by
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let r := registers flags
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [lock, Spend.keyHashLength size]
    decide
  have short : input.scriptSig.code.val.length ≤ 3840 := by rw [sig]; exact bound
  have args := (entry raw empty flags short small).reads (Spend.TxLimits.of_weight weight member)
    selected
  obtain ⟨addr, _, _, view⟩ := witness raw empty flags input.scriptSig.code.val small
  obtain ⟨word, off, _⟩ := masks flags
  have obj := loaded (sig := op :: tail) small
  have table := dispatch (sig := op :: tail) small
  have link : (0x6200 : Word) &&& ~~~1 = 0x6200 := by decide
  have fail : Spend.FirstFailure op tail 15 := .inl ⟨bad, rfl⟩
  obtain ⟨s, path, before, result, trace, ret, step, frame, verdict⟩ :=
    returns_badUnlock (flags := flags) (bias := 0) (r := r) ordered selected spent sig fail
      (bound.trans (by decide)) table.1 table.2.1.2.2
      (table.2.1.2.1.storeField 32 112 (by decide))
      (fun large _ => (noDispatch bad large).elim) (access (by decide)) obj frames
      (environment small) VerifySequencePool.fills (ready small) rfl link off
      (sigRangeInPage bound).2.1 (unlockingInPage small bound)
  refine ⟨result, ?_, frame.1, frame.2.1, frame.2.2.1,
    frame.2.2.2.1 (by decide : (0x4000 : Word) ≠ 0), verdict⟩
  unfold TruncatedOutcome
  rw [sig] at args view ⊢
  exact ⟨args, word, addr, view, obj, ⟨s, path, before, result, trace, ret, step, rfl⟩, frame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
