import BtcLean.Impl.ISA.X86.VerifyZeroKeyCompareControl
import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralPath
import BtcLean.Impl.ISA.X86.VerifySavedPairRelease
import BtcLean.Impl.ISA.X86.VerifyStackBackedReturn

/-!
  # The x86-64 cleanup environment after the empty key

  The interpreter kept the original saved registers. The
  protected external reads separately provide the mapped code,
  TLS guard and public return address.

  Checked claims:
  * The flagged verifier has its own guard, incoming registers and link.
  * Its failure branch and sized-delete target are both mapped.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {s : State}
  {hash signature : List UInt8} {m : Memory} {a : Word} {n : Nat}
  [supplied : Core.CallerMemory (BitVec 64)]

private theorem outsideZeroKeyUnlock {deep : Bool} (source : Source hash m deep)
    (safe : ExternalAt deep a n) (lo : 0x3000 ≤ a.toNat) :
    readLE m a n = readLE (memory (Script.payToPubKeyHashScript hash)) a n := by
  obtain ⟨sig, _, _, _, _, _, s, origin, keep⟩ := source
  have frame := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  exact (keep a n safe).trans ((origin.frame.1 _ _ safe.1).trans
    (frame _ _ (Core.SplitScript.apart ⟨safe.1.1.1, .inr lo⟩)))

/-- The original caller link at 0x5000, the thread guard and the
linked verifier and sized-delete images all survive to cleanup. -/
theorem ZeroKeyOriginal.cleanup {deep : Bool} (h : ZeroKeyOriginal flags signature s m)
    (source : Source hash m deep)
    (size : hash.length = 20) :
    Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000
        (flagRegisters flags) m ∧
      Mapped (coreAMD64VerifyScriptBase + 1216) failureCode m ∧
      UserSpan permissions.executable (coreAMD64VerifyScriptBase + 1216) failureCode.size := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have full := source.loaded (verifier small) (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)) (by decide)
  have ex : UserSpan permissions.executable coreAMD64VerifyScriptBase coreAMD64VerifyScript.size :=
    executable (by decide) (by decide +kernel)
  have tail := region_mapped full 1216 43
  have tex := region_span ex (by decide +kernel : 1216 + 43 ≤ coreAMD64VerifyScript.size)
  rw [← failureCode_eq] at tail tex
  have prefixMap := region_mapped full 0 873
  rw [BitVec.add_zero, ← part_eq] at prefixMap
  have initial := SequencePool.caller small
  have safe : ExternalAt deep (sp + 2632#64) 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩
  have guard : ExternalAt deep (0x6000 + 40) 8 :=
    ⟨externalGuard.1, by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩
  have del := source.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64SizedDeleteBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  exact ⟨⟨⟨prefixMap, executable (by decide) (by decide +kernel), held (by decide +kernel)⟩,
    ⟨del, executable (by decide) (by decide +kernel), held (by decide +kernel)⟩,
    readable (by decide), writable (by decide) (by decide), held (by decide),
    by decide, rfl, ⟨readable (by decide), safe.1.2.2,
      (outsideZeroKeyUnlock source safe (by decide)).trans initial.2, by decide⟩,
    h.caller.2.2.1, readable (by decide), externalGuard.1.2.2, held (by decide),
    (outsideZeroKeyUnlock source guard (by decide)).trans initial.1⟩, tail, tex⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
