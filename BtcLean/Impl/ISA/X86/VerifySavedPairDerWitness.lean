import BtcLean.Impl.ISA.X86.VerifySavedPairDerReject

/-!
  # A concrete flagged return for the encoding error

  The comparison and service path admits an execution for
  these same measured script bytes and Script flags.

  Checked claims:
  * A concrete public rejection restores the installed caller.
  * The public error is 23 and the return value is zero.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Secp256k1

/-- The encoding error admits a concrete public rejection at the
installed return address with status 23 and restored registers. -/
theorem RejectsDer.witness {m : Memory} {empty : Bool} {flags : Script.Flags}
    {sig pk hash signature key : List UInt8}
    (h : RejectsDer m empty flags sig pk hash signature key false) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u done,
      DerReturn flags hash signature key ptr address s target u done false ∧
      done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
      done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 23 := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, done, returned⟩ := ThroughCompare.witness h.2.2.2.2
  refine ⟨ptr, address, s, target, u, done, returned, ?_⟩
  obtain ⟨_, _, _, _, reached⟩ := returned
  exact ⟨reached.1, reached.2.1, reached.2.2.1, reached.2.2.2.1,
    reached.2.2.2.2.1 (show registers 9 ≠ 0 by decide)⟩

/-- For every matching commitment with DERSIG set and a malformed
signature the public rejection and the Script result agree. -/
theorem existsRejectedDer (m : Memory) (flags : Script.Flags)
    {tx : Tx} {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin}
    {left right : Script.Token} {hash : List UInt8}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (enabled : flags.derSig = true) (malformed : Der.isStrict left.data.dropLast = false) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install m (tx.inputWitness i).isEmpty⟩
    Script.scriptCheck flags coins i tx = false ∧ ∃ ptr address s target u done,
      DerReturn flags hash left.data right.data ptr address s target u done false ∧
      done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
      done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 23 := by
  intro supplied
  obtain ⟨reject, path⟩ :=
    rejectDer m flags ordered selected spent seq pk size same enabled malformed
  rw [reject] at path
  exact ⟨reject, path.witness⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
