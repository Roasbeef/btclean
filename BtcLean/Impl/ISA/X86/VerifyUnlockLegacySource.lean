import BtcLean.Impl.ISA.X86.VerifyLegacyLoader
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralSource

/-!
  # Caller bytes across x86-64 script execution

  The checker arguments overlap writable memory. An external read
  through the locking stack excludes each stack frame, scratch area
  and error word, even where the permission map permits writing.

  Checked claims:
  * Both reserved legacy intervals are external to the interpreter.
  * Each retained source preserves the supplied caller bytes there.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)

set_option maxRecDepth 65536

/-- Every transaction or checker argument byte lies in the live area
and outside all changes covered by the interpreter's external reads. -/
theorem externalLegacy {a : Word} (inside : Core.Legacy.region a) : External a 1 := by
  unfold Core.Legacy.region at inside
  have gap {base : Word} {n : Nat}
      (bounds : base.toNat + n ≤ 0x4808 ∨
        (0x4828 ≤ base.toNat ∧ base.toNat + n ≤ 0x2400000)) :
      DisjointRead base n a 1 := separate (by omega) (by omega) (by omega)
  exact ⟨⟨held (by omega), gap (by decide), gap (by decide), fun _ => gap (by decide)⟩,
    gap (by decide)⟩

/-- Both script runs and the subsequent handlers retain the same
caller bytes at every reserved transaction and checker address. -/
theorem Source.keepsLegacy [supplied : Core.CallerMemory (BitVec 64)]
    {hash : List UInt8} {m : Memory} (source : Source hash m) (size : hash.length = 20) :
    Tokenizer.Keeps Core.Legacy.region supplied.bytes m := by
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := source
  intro a inside
  have safe := externalLegacy inside
  have first := (keep a 1 safe).trans (lock.frame.1 a 1 safe.1)
  rw [readByte, readByte] at first
  have byte : m a = Split.memory sig (Script.payToPubKeyHashScript hash) a := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) first
  exact byte.trans (Core.Legacy.Loader.keeps (sig := sig) (fallback := supplied.bytes)
    (Split.legacySpace ((Spend.keyHashLength size).le.trans (by decide))) a inside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
