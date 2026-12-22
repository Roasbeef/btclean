import BtcLean.Impl.ISA.X86.VerifySavedPairDerReject
import BtcLean.Impl.ISA.X86.VerifySavedPairPrefix

/-!
  # The loaded P2PKH caller and its public DER rejection

  The encoding check follows the comparison on the same invocation.
  Both parts use the caller memory with the installed witness header.

  Checked claims:
  * One execution from the supplied image returns zero with status 23.
  * The return restores the caller's registers and thread base.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory readLE)

/-- A public DER rejection admits a path from the installed scripts
through comparison and the encoding check to the restored caller
at 0x5000 with a zero result and error 23. -/
theorem RejectsDer.reached {m : Memory} {empty : Bool} {flags : Script.Flags}
    {sig pk hash signature key : List UInt8}
    (h : RejectsDer m empty flags sig pk hash signature key false) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u done,
      ReachedComparison flags (flagMemory m empty sig pk) sig hash signature key
        ptr address s target u ∧
      DerReturn flags hash signature key ptr address s target u done false ∧
      done.pc = 0x5000 ∧ done.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) done.regs ∧
      done.regs 0 = 0 ∧ (readLE done.mem (registers 9) 4).truncate 32 = 23 := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, path, done, returned⟩ := ThroughCompare.reached h.2.2.2.2
  refine ⟨ptr, address, s, target, u, done, path, returned, ?_⟩
  obtain ⟨_, _, _, _, pc, fs, restore, result, status, _⟩ := returned
  exact ⟨pc, fs, restore, result, status (show registers 9 ≠ 0 by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
