import BtcLean.Impl.ISA.RV64.CoreSession
import BtcLean.Impl.ISA.RV64.CoreSecpService

/-!
  # The secp256k1 code and its static context in memory

  Core passes the static verification context to every call. A pointer in
  the data segment names it. The global offset table holds the address of
  that pointer.

  Checked claims:
  * Storage calls and stores to writable ranges preserve the code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

/-- The global offset table entry for the pointer to the context. -/
abbrev contextEntry : Word := coreRV64SecpContextGOTBase

/-- The four functions, the two pointers to the context and the context. -/
structure SecpMapped (p : Permissions) (m : Memory) : Prop where
  /-- The functions are mapped and executable. -/
  code : ∀ k : SecpService, Mapped k.base k.image m ∧ TextAccess p k.base k.image.size
  /-- The table entry names the pointer. -/
  entry : readLE m contextEntry 8 = coreRV64SecpContextSlotBase
  /-- The table entry can be read. -/
  entryRead : DataAccess p.readable contextEntry 8
  /-- The pointer names the context. -/
  slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase
  /-- The pointer can be read. -/
  slotRead : DataAccess p.readable coreRV64SecpContextSlotBase 8
  /-- The context has its loaded bytes. -/
  context : Mapped coreRV64SecpContextBase coreRV64SecpContextLoaded m
  /-- The context can be read. -/
  contextRead : Span p.readable coreRV64SecpContextBase coreRV64SecpContextLoaded.size

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {mine : List (Word × Nat)} {k : Nat}

/-- They stay mapped while a routine uses only its own storage. -/
theorem SecpMapped.work (h : SecpMapped p base) (write : Span p.writable S.1 S.2)
    (entryOwn : H.Owned base contextEntry 8) (entryAway : Apart S (contextEntry, 8))
    (slotOwn : H.Owned base coreRV64SecpContextSlotBase 8)
    (slotAway : Apart S (coreRV64SecpContextSlotBase, 8))
    (own : H.Owned base coreRV64SecpContextBase coreRV64SecpContextLoaded.size)
    (away : Apart S (coreRV64SecpContextBase, coreRV64SecpContextLoaded.size))
    (work : HeapWork H S base m mine k) : SecpMapped p m := by
  refine ⟨fun k => ⟨work.keeps.mapped (fun i lt => ?_) (fun r mem => ?_) (h.code k).1,
    (h.code k).2⟩, (work.read entryOwn entryAway.reads).trans h.entry, h.entryRead,
    (work.read slotOwn slotAway.reads).trans h.slot, h.slotRead,
    work.keeps.mapped own (fun r mem => ?_) h.context, h.contextRead⟩
  · by_contra free
    exact p.protectedCode _ ((h.code k).2.2.2 i lt) (H.usable _ _ free).2
  · exact List.mem_singleton.mp mem ▸ writeApart write (h.code k).2.2
  · exact List.mem_singleton.mp mem ▸ away.reads

end BtcLean.Impl.ISA.RV64.CoreSpend
