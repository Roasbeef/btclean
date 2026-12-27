import BtcLean.Impl.ISA.Core.CacheTableFields
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.X86.CacheTableCode
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The contract for the lock of the signature cache on x86-64

  A lookup takes the lock of the cache for reading and a new entry takes it for
  writing. The three functions belong to the C library, and the code enters
  them through their PLT stubs. The model has one thread, so the contract says
  that each call succeeds and returns zero.

  Checked claims:
  * Every admitted call has a reply, so the contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.X86.CacheLock

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (CacheTable)
open CoreSha (Back)

/-- A call of one of the three functions for the lock of the cache. -/
structure Ready (p : Permissions) (T : CacheTable) (s : State) : Prop where
  /-- Control has reached the mapped stub of a function. -/
  entry : ∃ k ∈ [CacheTableCode.readLock, .writeLock, .unlock], s.pc = k.base ∧
    Mapped k.base k.code s.mem ∧ UserSpan p.executable k.base k.code.size
  /-- The stack has the SysV alignment and 4 KiB of scratch space. -/
  stack : SysVEntry p 4096 s
  /-- RDI is the lock. -/
  lock : s.regs 7 = T.lock.1
  /-- The lock can be read and written and lies outside this stack. -/
  target : UserSpan p.readable T.lock.1 T.lock.2 ∧ UserSpan p.writable T.lock.1 T.lock.2 ∧
    DisjointRead (s.regs 4 - 4096) 4104 T.lock.1 T.lock.2

/-- The contract for the three functions. -/
def library (p : Permissions) (T : CacheTable) : Library where
  ready s := Ready p T s
  reply s t := Back s t ∧ t.regs 0 = 0 ∧ Changes [(s.regs 4 - 4096, 4096), T.lock] s.mem t.mem

variable {p : Permissions} {T : CacheTable} {s : State}

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies (_ : (library p T).ready s) : ∃ t, (library p T).reply s t := by
  refine ⟨{ pc := readLE s.mem (s.regs 4) 8
            regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then 0
              else if j = dfSlot then 0 else s.regs j
            flags := s.flags
            mem := s.mem
            fsBase := s.fsBase }, ⟨rfl, rfl, ?_, rfl, ?_⟩, rfl, .refl⟩
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]

end BtcLean.Impl.ISA.X86.CacheLock
