import BtcLean.Impl.ISA.Core.LegacyLoaderEntry
import BtcLean.Impl.ISA.RV64.VerifySplitFixtureMemory

/-!
  # The RV64 Core caller with an explicit transaction

  The original segment table and script page take priority over the
  supplied memory. The segment at 0x4800 ends exactly where the
  checker arguments start. The transaction lies above the loader's
  constant data and below the runtime heap.

  Checked claims:
  * A zero fallback recovers the previous split caller.
  * Every loader segment misses both reserved legacy intervals.
  * The actual argument registers name the two scripts and checker
    in the same memory as the linked ECDSA method.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.EvalImages
open VerifySequenceFixture (parts regs imageIndex)

set_option maxRecDepth 32768

/-- Install the original split caller over the supplied transaction memory. -/
def memoryWith (fallback : Memory) (sig pk : List UInt8) : Memory :=
  Core.Legacy.Loader.memory fallback (parts pk) sig

/-- Zero-filled gaps retain exactly the old caller image. -/
theorem memoryWith_zero (sig pk : List UInt8) :
    memoryWith (fun _ => 0) sig pk = memory sig pk := by
  rw [memoryWith, Core.Legacy.Loader.zero, memory, VerifySequenceFixture.memory_zero]

variable {fallback : Memory} {sig pk : List UInt8}

/-- Every listed RV64 segment leaves the checker arguments and
the entire transaction region available to the fallback. -/
theorem legacySpace (small : pk.length ≤ 10000) :
    (parts pk).all Core.Legacy.Loader.clear = true := by
  refine Core.Legacy.Loader.clear_of_script (i := 9) small ?_ rfl ?_
  · change ((parts []).take 9).all Core.Legacy.Loader.clear = true
    decide +kernel
  · change ((parts []).drop 10).all Core.Legacy.Loader.clear = true
    decide +kernel

/-- Both ABI script arguments and the checker come from the same memory
as the two relocated method words and the linked ECDSA text. -/
theorem legacyEntry (short : sig.length ≤ 3840) (small : pk.length ≤ 10000) :
    Core.Legacy.Loader.Entry (memoryWith fallback sig pk) fallback sig pk
      (regs 10) (regs 11) (regs 14) (coreRV64TransactionCheckerVTableBase + 16)
      coreRV64CheckECDSASignatureBase 0x64ed34 coreRV64CheckECDSASignature :=
  Core.Legacy.Loader.entry (VerifySequenceFixture.ordered small) (legacySpace small) short small
    (d := 9) rfl rfl rfl rfl (j := imageIndex (coreRV64TransactionCheckerVTableBase + 16))
    (k := imageIndex ((coreRV64TransactionCheckerVTableBase + 16) + 48))
    (l := imageIndex coreRV64CheckECDSASignatureBase) rfl rfl rfl
    (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
