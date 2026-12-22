import BtcLean.Impl.ISA.X86.EvalZeroPushed
import BtcLean.Impl.ISA.X86.VerifyNullDupPath

/-!
  # Returning the zero-length signature to x86-64 VerifyScript

  The original scriptSig occupies the verifier's input page, including
  the first push's length bytes. The linked interpreter returns the same
  two stack headers for each encoding, so the verifier can use its usual
  backup and locking paths from the return instruction onward.

  Checked claims:
  * The call from the installed scriptSig returns to VerifyScript +324.
  * The main stack stores the null signature and key, with the flags and witness retained.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp low)
open Core.SplitScript (src)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {op : UInt8} {key : Script.Token}

/-- The installed script returns the actual empty item and key to the
original verifier at the P2SH decision with the backup still null. -/
theorem unlockZero (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.ZeroSignaturePush sig op key) (small : pk.length ≤ 10000) :
    ∃ t, NullEntry flags key.data (flagMemory m empty sig pk) t ∧
      NullStack flags key.data (flagMemory m empty sig pk) t := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have short := seq.length.trans (by decide : 530 ≤ 3840)
  have srcAt : src.toNat = 0x2100 := rfl
  have allowed := flagRegisters.push flags
  have res := flagMemory.resources m empty flags sig small
  have ctx := Split.context (sig := sig) small
  have unlock := Split.unlockingInPage small short
  obtain ⟨_, s, path, start⟩ := reachUnlocking (r := flagRegisters flags) (f := .unknown)
    ctx (Split.original small).1 rfl allowed.1
  obtain ⟨prog, env, nulls, apart, policy, initial⟩ :=
    res.unlockAdmitted ctx allowed.2.1 unlock (held (by omega))
      (separate (by decide) (by omega)
        (.inr (le_trans (by omega : src.toNat + sig.length ≤ 0x3000) (by decide))))
      (readable (by omega)) (held (by decide +kernel)) path start
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    rw [show flagRegisters flags 7 = registers 7 by rfl]
    exact ⟨held (by decide), separate (by decide) (by decide) (by decide),
      unlock.object.1.storeField 1984 24 (by decide)⟩
  have supply : Supply s.mem 0 :=
    (Split.supply (sig := sig) small).frame (fun _ safe => path.frame safe)
  have result := Eval.Payload.Initial.returns_zeroSignature (f := s.flags)
    prog env nulls apart object policy supply seq
  change (⟨coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ : State) = s at initial
  rw [initial] at result
  obtain ⟨back, run, ready, last, t, trace, retOp, step, done⟩ := result
  refine ⟨t, ⟨s, back, last, path, start, run, trace, retOp, step, done⟩, ?_⟩
  obtain ⟨pc, tls, abi, yes, header, fit, stored, effects, mapped⟩ := done
  obtain ⟨unlocked, top, bp, backup⟩ :=
    start.afterEffects tls abi effects ctx.status res.copy.depth res.frame
  rw [start.1.2.2.2.2.2.1] at header
  exact ⟨pc, yes, ⟨top, bp⟩, unlocked, backup,
    ⟨by simp, fit, header, stored⟩, Eval.Payload.Initial.earlierZero.append
      (by decide) seq.bounds.2, ready.path (trace.tail step), unlocked.2.2.2.2.2.2,
      fun image ex span => mapped (Eval.preserve path image ex) ex span⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
