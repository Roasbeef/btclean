import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SignatureCacheImages

/-!
  # The lookup in Core's signature cache on RV64

  SignatureCache::Get takes the shared lock of the cache, compares an entry
  with the eight places that its hash selects and may mark the entry that it
  finds for collection. Its code calls the lock functions of the C library and
  stays outside the proof. This contract gives the caller obligations and the
  effect.

  A call may change the lock, the marks and the 4 KiB below the stack pointer.
  It keeps the callee-saved registers.

  Checked claims:
  * Every admitted call has a reply.
-/

namespace BtcLean.Impl.ISA.RV64.CacheGet

open BtcLean.Impl.Btcd.RiscV (Word State DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Core (CacheSeat)
open CoreSha (Back Below)
open ShaReply (argument)

/-- The conditions at the entry of a lookup in the cache at `seat`. -/
structure Entry (p : Permissions) (seat : CacheSeat) (s : State) : Prop where
  /-- Control has reached the linked entry. -/
  pc : s.pc = coreRV64SignatureCacheGetBase
  /-- The linked bytes are mapped and executable. -/
  text : Mapped coreRV64SignatureCacheGetBase coreRV64SignatureCacheGet s.mem ∧
    TextAccess p coreRV64SignatureCacheGetBase coreRV64SignatureCacheGet.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : (s.regs 2).toNat % 16 = 0
  /-- The return address is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- The function may use 4 KiB below the stack pointer. -/
  scratch : Span p.readable (s.regs 2 - 4096) 4096 ∧ Span p.writable (s.regs 2 - 4096) 4096
  /-- A0 is the cache. -/
  place : s.regs 10 = seat.place
  /-- A1 addresses the entry. -/
  entry : Span p.readable (s.regs 11) 32 ∧ Below s (s.regs 11) 32
  /-- A2 asks for the mark. -/
  erase : s.regs 12 = 1
  /-- The cache holds its entries. -/
  stored : seat.Stored s.mem

/-- The contract for lookups. `known` tells which entries the cache at `seat`
holds. -/
def library (p : Permissions) (seat : CacheSeat) (known : List UInt8 → Bool) : Library where
  ready := Entry p seat
  reply s t := Back s t ∧
    t.regs 10 = (if known (argument s.mem (s.regs 11) 32#64) then 1 else 0) ∧
    Changes ((s.regs 2 - 4096, 4096) :: seat.idle) s.mem t.mem

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem library_replies {p : Permissions} {seat : CacheSeat} {known : List UInt8 → Bool}
    {s : State} (_ : (library p seat known).ready s) :
    ∃ t, (library p seat known).reply s t := by
  refine ⟨⟨s.regs 1, fun j => if j = 10 then
    (if known (argument s.mem (s.regs 11) 32#64) then 1 else 0) else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ?_⟩, rfl, Changes.refl⟩
  have : j ≠ 10 := by rintro rfl; exact absurd mem (by decide)
  exact ite_eq_right this

end BtcLean.Impl.ISA.RV64.CacheGet
