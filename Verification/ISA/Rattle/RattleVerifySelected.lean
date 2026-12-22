import RattleVerifyReached
import RattleVerifyStatus
import RattleVerifyObserved

/-!
  # The selected P2PKH input and the Core x86-64 return

  The linked proof supplies the comparison and the selected
  interpreter result. The final array service resumes exactly
  at the canary load in the mapped VerifyScript image. The
  processor starts there and returns to the public caller.

  Checked claims:
  * Both decisions use the actual response after the final delete.
  * Twelve cycles return the flagged Script verdict and the status in RAM.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase coreAMD64VerifyScript)
open BtcLean.Secp256k1
open Core.SecpParse (Faithful)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash : List UInt8}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

/-- For two nonempty P2PKH pushes the original caller reaches the
selected comparison and the last sized-delete response. Starting
there, twelve Rattle cycles on the mapped Core bytes return the
flagged Script decision in RAX and its status in physical memory. -/
theorem core_verify_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (rep : Faithful encode sig) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    let ok := Script.scriptCheck .none coins i tx
    let yes := Script.scriptCheck flags coins i tx
    let code := pairStatus flags hash left.data right.data ok yes
    LoadedPair flags tx i input coin ∧ ∃ ptr address origin target u back out,
      ReachedComparison flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data ptr address origin target u ∧
      RetiredPair encode sig w flags tx i coin hash left.data right.data size
        ptr address origin target u back out ok yes ∧
      PairOutcome encode sig w flags tx i coin hash left.data right.data size
        ptr address origin target u out ok yes ∧
      back.pc = coreAMD64VerifyScriptBase + 836 ∧
      Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) back.mem ∧
      RetireRun flags yes back out ∧
      out.regs 0 = Verify.answer yes ∧
      (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32 ∧
      VerifyCycles flags yes code back out := by
  intro supplied ok yes code
  obtain ⟨loaded, ptr, address, origin, target, u, _, reached, path, _⟩ :=
    existsPairReturn_of_weight flags valid weight member ordered selected spent seq pk size rep w
  obtain ⟨back, out, retired⟩ := retire_pair reached path
  obtain ⟨checked, run⟩ := retired.checked
  have mapping := run.1.env.code.1
  rw [Verify.part_eq] at mapping
  have zero := retired.success
    (Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk size)
  exact ⟨loaded, ptr, address, origin, target, u, back, out, reached, retired, checked,
    run.1.pc, mapping, run, run.2.2.2.2.2.2.2, retired.status, run.observe retired.status zero⟩

#assert_axioms core_verify_of_weight

end BtcLean.Impl.ISA.X86.Rattle
