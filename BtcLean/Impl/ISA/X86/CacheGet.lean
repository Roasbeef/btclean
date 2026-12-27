import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.CoreShaEntry
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The lookup in Core's signature cache on x86-64

  SignatureCache::Get takes the shared lock of the cache, compares an entry
  with the eight places that its hash selects and may mark the entry that it
  finds for collection. Its code calls the lock functions of the C library and
  stays outside the proof. This contract gives the caller obligations and the
  effect.

  A call may change the lock, the marks and the 4 KiB below the return link.
  It keeps the callee-saved registers. The result is in the low byte of RAX.

  Checked claims:
  * Every admitted call has a reply.
-/

namespace BtcLean.Impl.ISA.X86.CacheGet

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (CacheSeat)
open CoreSha (Back Below)
open ShaReply (argument)

/-- The conditions at the entry of a lookup in the cache at `seat`. -/
structure Entry (p : Permissions) (seat : CacheSeat) (s : State) : Prop where
  /-- Control has reached the linked entry. -/
  pc : s.pc = coreAMD64SignatureCacheGetBase
  /-- The linked bytes are mapped and executable. -/
  text : Mapped coreAMD64SignatureCacheGetBase coreAMD64SignatureCacheGet s.mem ∧
    UserSpan p.executable coreAMD64SignatureCacheGetBase coreAMD64SignatureCacheGet.size
  /-- The stack, the return link and the direction flag. -/
  abi : SysVEntry p 4096 s
  /-- RDI is the cache. -/
  place : s.regs 7 = seat.place
  /-- RSI addresses the entry. -/
  entry : UserSpan p.readable (s.regs 6) 32 ∧ Below s (s.regs 6) 32
  /-- EDX asks for the mark. -/
  erase : s.regs 2 = 1
  /-- The cache holds its entries. -/
  stored : seat.Stored s.mem

/-- The contract for lookups. `known` tells which entries the cache at `seat`
holds. -/
def library (p : Permissions) (seat : CacheSeat) (known : List UInt8 → Bool) : Library where
  ready := Entry p seat
  reply s t := Back s t ∧
    (t.regs 0).truncate 8 = (if known (argument s.mem (s.regs 6) 32#64) then 1#8 else 0#8) ∧
    Changes ((s.regs 4 - 4096, 4096) :: seat.idle) s.mem t.mem

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies {p : Permissions} {seat : CacheSeat} {known : List UInt8 → Bool}
    {s : State} (_ : (library p seat known).ready s) :
    ∃ t, (library p seat known).reply s t := by
  refine ⟨{
    pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8
      else if j = 0 then (if known (argument s.mem (s.regs 6) 32#64) then 1 else 0)
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := s.mem
    fsBase := s.fsBase }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, ?_, Changes.refl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · cases known (argument s.mem (s.regs 6) 32#64) <;> rfl

end BtcLean.Impl.ISA.X86.CacheGet
