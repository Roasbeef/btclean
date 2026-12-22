import BtcLean.Impl.ISA.X86.VerifySavedPairMismatch
import BtcLean.Impl.ISA.X86.VerifySavedPairPrefix

/-!
  # The loaded P2PKH caller and its public mismatch return

  The comparison and the Boolean test share the state after both
  operands have been released. This connects the public rejection
  to the scripts and witness header installed at entry.

  Checked claims:
  * One execution from the supplied image returns zero with status 11.
  * The return restores the caller's registers and thread base.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)

/-- A public mismatch rejection admits a path from the installed
scripts through comparison to the restored caller at 0x5000 with
a zero result and error 11. -/
theorem RejectsCommitment.reached {m : Memory} {empty : Bool} {flags : Script.Flags}
    {sig pk hash signature key : List UInt8}
    (h : RejectsCommitment m empty flags sig pk hash signature key false) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u done,
      ReachedComparison flags (flagMemory m empty sig pk) sig hash signature key
        ptr address s target u ∧
      MismatchReturn flags hash signature key ptr address s target u done false ∧
      done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
      done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 11 := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, path, done, returned⟩ := ThroughCompare.reached h.2.2.2.2
  refine ⟨ptr, address, s, target, u, done, path, returned, ?_⟩
  obtain ⟨_, _, _, _, _, _, pc, fs, restore, result, status, _⟩ := returned
  exact ⟨pc, fs, restore, result, status (show registers 9 ≠ 0 by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
