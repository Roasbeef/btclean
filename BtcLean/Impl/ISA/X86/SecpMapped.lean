import BtcLean.Impl.ISA.X86.Session
import BtcLean.Impl.ISA.X86.SecpService

/-!
  # The secp256k1 code and its static context in memory

  Core passes the static verification context to every call. A pointer in
  the data segment names it.

  Checked claims:
  * Storage calls and stores to writable ranges preserve the code.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The four functions, the pointer to the context and the context. -/
structure SecpMapped (p : Permissions) (m : Memory) : Prop where
  /-- The functions are mapped and executable. -/
  code : ∀ k : SecpService, Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size
  /-- The pointer names the context. -/
  slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase
  /-- The pointer can be read. -/
  slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8
  /-- The context has its loaded bytes. -/
  context : Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded m
  /-- The context can be read. -/
  contextRead : UserSpan p.readable coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {mine : List (Word × Nat)} {k : Nat}

/-- They stay mapped while a routine uses only its own storage. -/
theorem SecpMapped.work (h : SecpMapped p base) (write : UserSpan p.writable S.1 S.2)
    (slotOwn : H.Owned base coreAMD64SecpContextSlotBase 8)
    (slotAway : Apart S (coreAMD64SecpContextSlotBase, 8))
    (own : H.Owned base coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size)
    (away : Apart S (coreAMD64SecpContextBase, coreAMD64SecpContextLoaded.size))
    (work : HeapWork H S base m mine k) : SecpMapped p m := by
  refine ⟨fun k => ⟨work.keeps.mapped (fun i lt => ?_) (fun r mem => ?_) (h.code k).1,
    (h.code k).2⟩, (work.read slotOwn slotAway.reads).trans h.slot, h.slotRead,
    work.keeps.mapped own (fun r mem => ?_) h.context, h.contextRead⟩
  · by_contra free
    exact p.protectedCode _ ((h.code k).2.2 i lt).2 (H.usable _ _ free).2.2
  · exact List.mem_singleton.mp mem ▸ write.apart (h.code k).2
  · exact List.mem_singleton.mp mem ▸ away.reads

end BtcLean.Impl.ISA.X86
