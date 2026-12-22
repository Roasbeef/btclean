import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupVerifyPath

/-!
  # Nonvacuous execution of the EQUALVERIFY decision

  Universal continuation proofs quantify over legal comparison
  replies. Instantiating each reached service in order gives a
  concrete successor without assuming a byte-comparison oracle.

  Checked claims:
  * Any comparison continuation holds for a reached sequence of states.
  * Every two-push P2PKH call has an instance of its selected outcome.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash signature key : List UInt8}
  {call target invoked : State}

variable {m : Memory} {sig : List UInt8} {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- Any verified continuation under the comparison contract has an
instance. Each hash uses its entry memory as scratch and the actual
comparison inputs permit a result for the same invocation. -/
theorem ThroughCompare.witness [Core.CallerMemory (BitVec 64)]
    {P : Word → Word → State → State → State → Prop}
    (h : ThroughCompare flags m sig hash signature key P) :
    ∃ ptr address s target u, P ptr address s target u := by
  obtain ⟨ptr, address, s, _, _, _, _, call, _, _, write⟩ := h
  obtain ⟨_, fin, _, _, finish⟩ := write call.mem
  obtain ⟨_, _, _, _, _, _, writer, _, _, writeRipe⟩ := finish fin.mem
  obtain ⟨_, last, _, _, finishRipe⟩ := writeRipe writer.mem
  obtain ⟨_, _, _, _, _, _, target, invoked, _, _, _, site, _, _, choose⟩ := finishRipe last.mem
  obtain ⟨ret, reply⟩ := site.possible
  obtain ⟨_, _, u, _, _, _, reached⟩ := choose ret reply invoked.mem invoked.regs
  exact ⟨ptr, address, s, target, u, reached⟩

/-- For every eligible pair of scripts and caller flag word,
one execution reaches the concrete state selected by HASH160. -/
theorem existsVerifiedCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u done,
      Consumed flags hash left.data right.data ptr address s target u done ∧
      AfterEqual flags hash left.data right.data s done := by
  intro supplied
  exact (verifyCommitment m empty flags seq pk size).witness

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
