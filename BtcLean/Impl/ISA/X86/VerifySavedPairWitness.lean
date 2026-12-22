import BtcLean.Impl.ISA.X86.VerifySavedPairMismatch

/-!
  # A concrete flagged return for every mismatching input

  The universal proof quantifies over each admissible comparison
  reply. The checked inputs also permit such a reply, so the
  branch has an actual public return.

  Checked claims:
  * Each mismatching input admits a return at 0x5000 with status 11.
  * The original caller registers are restored and Script also rejects.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)

/-- Choosing service scratch and an actual comparison reply produces
a concrete public return with error 11 and the input registers restored. -/
theorem RejectsCommitment.witness {m : Memory} {empty : Bool} {flags : Script.Flags}
    {sig pk hash signature key : List UInt8}
    (h : RejectsCommitment m empty flags sig pk hash signature key false) :
    ∃ ptr address s target u done,
      MismatchReturn flags hash signature key ptr address s target u done false ∧
      done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
      done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 11 := by
  let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨ptr, address, s, target, u, done, returned⟩ := ThroughCompare.witness h.2.2.2.2
  refine ⟨ptr, address, s, target, u, done, returned, ?_⟩
  obtain ⟨_, _, _, _, _, _, reached⟩ := returned
  exact ⟨reached.1, reached.2.1, reached.2.2.1, reached.2.2.2.1,
    reached.2.2.2.2.1 (show registers 9 ≠ 0 by decide)⟩

/-- For any selected input with a mismatching key hash the same
Script rejection has a public machine witness under the chosen flags. -/
theorem existsRejectedCommitment (m : Memory) (flags : Script.Flags)
    {tx : Tx} {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin}
    {left right : Script.Token} {hash : List UInt8}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 right.data ≠ hash) :
    Script.scriptCheck flags coins i tx = false ∧ ∃ ptr address s target u done,
      MismatchReturn flags hash left.data right.data ptr address s target u done false ∧
      done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
      done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 11 := by
  obtain ⟨reject, path⟩ := rejectCommitment m flags ordered selected spent seq pk size wrong
  rw [reject] at path
  exact ⟨reject, path.witness⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
