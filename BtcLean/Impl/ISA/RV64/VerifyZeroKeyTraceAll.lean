import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceReject

/-!
  # The selected RV64 VerifyScript trace for an empty-key mismatch

  Install the actual transaction and witness first. Every instruction
  interval and every service step uses this one caller and shares its
  boundary states with the preceding and following interval.

  Checked claims:
  * The mismatch path runs from the loaded VerifyScript entry to RET
    using one allocator, the four hash methods and the comparison.
  * The original caller observes the Script verdict, a restored
    register frame and script error 11.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {flags : Flags} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {hash : List UInt8} {signature : Script.Token} {op : UInt8} {block : BtcLean.Block}

/-- A single trace from the loaded VerifyScript entry uses the
transaction and witness memory selected by the original caller. -/
def ZeroKeyExecution (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (result : State) : Prop :=
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  ZeroKeyTrace ⟨coreRV64VerifyScriptBase, registers flags,
    initial raw empty input.scriptSig.code.val coin.output.scriptPubKey.code.val⟩ result

/-- The returned mismatch executes from the exact caller memory and
joins the two interpreter calls, all service replies and both returns. -/
theorem ZeroKeyReturnedMismatch.trace {result : State}
    (h : ZeroKeyReturnedMismatch flags tx i input coin hash signature result)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) : ZeroKeyExecution flags tx i input coin result := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, entry, compare, _, _, _, _, _, _, failure, returned⟩ := h
  unfold ZeroKeyExecution
  rw [lock.trans (Spend.keyHashEncoding size)]
  exact .trans entry.trace (.trans compare.trace (.trans failure.trace returned.trace))

/-- On a selected empty-key spend whose commitment differs from the
computed digest, the loaded RV64 caller returns false with error 11.
Its observed register and error slot both agree with Script. -/
theorem zeroKeyTrace_of_weight (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 [] ≠ hash) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ZeroKeyRejectsCommitment flags tx i input coin hash signature ok ∧
    ∃ result, ZeroKeyReturnedMismatch flags tx i input coin hash signature result ∧
      ZeroKeyExecution flags tx i input coin result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 ∧
      (result.regs 10 == 1) = ok ∧ ((readLE result.mem 0x4000 4).truncate 32 == 0) = ok := by
  obtain ⟨no, returns⟩ :=
    zeroKeyRejectCommitment_of_weight flags weight member ordered selected spent push pk size
      different
  refine ⟨no, returns, ?_⟩
  rw [no] at returns
  obtain ⟨result, path, pc, restore, bit, code⟩ := returns.witness
  refine ⟨result, path, path.trace pk size, pc, restore, bit, code, ?_⟩
  rw [bit, code, no]
  decide

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
