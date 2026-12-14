import BtcLean.Crypto.Sha256
import BtcLean.Impl.ISA.X86.Movdqa

/-!
  # Initial SHA-256 words in the x86-64 Core pin

  MOVDQA reads two 64-bit halves in little-endian order.
  Each half packs two successive words from the independent
  SHA-256 specification.

  Checked claims:
  * The pinned bytes load exactly the eight initial hash words.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.EvalImages

variable {m : Memory}

/-- A little-endian pair of consecutive SHA-256 initial words. -/
def ivPair (i : Nat) : Word :=
  (Sha256.initialHash[2 * i]!.toBitVec.zeroExtend 64) |||
  (Sha256.initialHash[2 * i + 1]!.toBitVec.zeroExtend 64 <<< 32)

/-- Four 64-bit halves of the mapped initial vector supply the
SHA-256 state in the same order as the independent specification. -/
theorem initialWords (mapped : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV m) :
    readLE m coreAMD64Sha256IVBase 8 = ivPair 0 ∧
    readLE m (coreAMD64Sha256IVBase + 8) 8 = ivPair 1 ∧
    readLE m (coreAMD64Sha256IVBase + 16) 8 = ivPair 2 ∧
    readLE m (coreAMD64Sha256IVBase + 24) 8 = ivPair 3 := by
  have eq := readText (by decide) mapped
  exact ⟨(eq 0 8 (by decide)).trans (by decide +kernel),
    (eq 8 8 (by decide)).trans (by decide +kernel),
    (eq 16 8 (by decide)).trans (by decide +kernel),
    (eq 24 8 (by decide)).trans (by decide +kernel)⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
