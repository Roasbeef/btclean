import BtcLean.Impl.ISA.Core.CacheImports
import BtcLean.Impl.ISA.Core.CacheTableFields
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The contract for the lock of the signature cache on RV64

  A lookup takes the lock of the cache for reading and a new entry takes it for
  writing. The three functions belong to the C library, and the code reads
  their addresses from the global offset table. The model has one thread, so
  the contract says that each call succeeds and returns zero.

  Checked claims:
  * Every admitted call has a reply, so the contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.RV64.CacheLock

open BtcLean.Impl.Btcd.RiscV (Word State)
open Core (CacheImports CacheTable)
open CoreSha (Back Below)

/-- A call of one of the three functions for the lock of the cache. -/
structure Ready (p : Permissions) (T : CacheTable) (I : CacheImports) (s : State) : Prop where
  /-- Control has reached a function. -/
  pc : s.pc = I.read ∨ s.pc = I.write ∨ s.pc = I.unlock
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The call may use 4 KiB below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - 4096) 4096 ∧ Span p.writable (s.regs 2 - 4096) 4096
  /-- A0 is the lock. -/
  lock : s.regs 10 = T.lock.1
  /-- The lock can be read and written and lies outside this stack. -/
  target : Span p.readable T.lock.1 T.lock.2 ∧ Span p.writable T.lock.1 T.lock.2 ∧
    Below s T.lock.1 T.lock.2

/-- The contract for the three functions. -/
def library (p : Permissions) (T : CacheTable) (I : CacheImports) : Library where
  ready s := Ready p T I s
  reply s t := Back s t ∧ t.regs 10 = 0 ∧ Changes [(s.regs 2 - 4096, 4096), T.lock] s.mem t.mem

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {s : State}

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies (_ : (library p T I).ready s) : ∃ t, (library p T I).reply s t := by
  refine ⟨⟨s.regs 1, fun j => if j = 10 then 0 else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ?_⟩, rfl, .refl⟩
  exact ite_eq_right (by rintro rfl; revert mem; decide)

end BtcLean.Impl.ISA.RV64.CacheLock
