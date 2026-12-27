import BtcLean.Impl.ISA.Core.CacheImports
import BtcLean.Impl.ISA.Core.CacheLoader
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.X86.CacheCode
import BtcLean.Impl.ISA.X86.CacheTableCode

/-!
  # The code of a caching checker for the concrete memory on x86-64

  The loader of the witness proofs lacks the code and the method table of the
  checker with a signature cache, and the code of the cache itself. The caller
  supplies them at their linked addresses.

  Checked claims:
  * The parts do not overlap and lie among the linked images.
  * The method tables of both classes lie there too.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (CacheImports LoadedCache)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

set_option maxRecDepth 65536

variable {seen : Option LoadedCache}

/-- The method table of the checker with this cache. -/
def methodsOf : Option LoadedCache → Word
  | none => coreAMD64TransactionCheckerSlot
  | some _ => coreAMD64CachingCheckerSlot

/-- The thread library belongs to a shared object, so its functions lie far
above the program. The code reads one of their addresses. -/
def imports : CacheImports where
  threads := 0x700000000300

/-- The functions that only a checker with a signature cache calls, with the
functions of the cache itself and the stubs for its lock. -/
def cacheCodes : List (Word × Array (BitVec 8)) :=
  let cache := fun k : CacheCode => (k.base, k.code)
  let table := fun k : CacheTableCode => (k.base, k.code)
  [table .writeLock, table .readLock, table .unlock, table .epochCheck, table .insert,
    cache .ecdsaEntry, cache .schnorrEntry, cache .get, table .set, cache .ecdsa, cache .schnorr,
    cache .schnorrBase]

/-- The code of the caching checker and of the cache, the method table and the
entry of the global offset table in the order of their addresses. -/
def cachingParts : List Segment :=
  cacheCodes.map (fun c => .image c.1 c.2) ++
    [.field coreAMD64CachingCheckerSlot coreAMD64CachingCheckerRelocations[1],
      .field (coreAMD64CachingCheckerSlot + 8) coreAMD64CachingCheckerRelocations[2],
      .field (coreAMD64CachingCheckerSlot + 16) coreAMD64CachingCheckerRelocations[3],
      .field (coreAMD64CachingCheckerSlot + 24) coreAMD64CachingCheckerRelocations[4],
      .field (coreAMD64CachingCheckerSlot + 48) coreAMD64CachingCheckerRelocations[7],
      .field (coreAMD64CachingCheckerSlot + 56) coreAMD64CachingCheckerRelocations[8],
      .field coreAMD64ThreadsGOT imports.threads]

/-- The caller's memory with these parts. -/
def cached (m : Memory) : Memory := Segment.loadWith m cachingParts

/-- The parts do not overlap. -/
theorem cachingOrdered : Segment.ordered 0 cachingParts = true := by decide +kernel

/-- All parts lie among the linked images. -/
theorem cachingPlace : ∀ s ∈ cachingParts,
    0x50000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- So does the method table of either class. -/
theorem methodsPlace : 0x50000 ≤ (methodsOf seen).toNat ∧ (methodsOf seen).toNat + 64 ≤ 0x1000000 ∧
    (methodsOf seen).toNat % 8 = 0 := by
  have tables : (0x50000 ≤ coreAMD64TransactionCheckerSlot.toNat ∧
      coreAMD64TransactionCheckerSlot.toNat + 64 ≤ 0x1000000 ∧
        coreAMD64TransactionCheckerSlot.toNat % 8 = 0) ∧
      0x50000 ≤ coreAMD64CachingCheckerSlot.toNat ∧
        coreAMD64CachingCheckerSlot.toNat + 64 ≤ 0x1000000 ∧
          coreAMD64CachingCheckerSlot.toNat % 8 = 0 := by decide
  cases seen
  · exact tables.1
  · exact tables.2

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
