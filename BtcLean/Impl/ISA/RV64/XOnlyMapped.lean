import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.RV64.WitnessHashCall
import BtcLean.Impl.ISA.RV64.XOnlyService

/-!
  # The secp256k1 code and its static context for RV64 XOnlyPubKey

  Core passes the static verification context to every call. The global
  offset table names a pointer in the data segment, and this pointer names
  the context.

  Checked claims:
  * Writes to writable ranges that avoid the pointers and the context
    preserve the code and the context.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.WitnessHash (codeAway)

/-- The four functions, both pointers and the context. -/
structure Linked (p : Permissions) (m : Memory) : Prop where
  /-- The functions are mapped and executable. -/
  code : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- The global offset table names the pointer. -/
  got : readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextSlotBase
  /-- The entry can be read. -/
  gotRead : Span p.readable coreRV64SecpContextGOTBase 8
  /-- The pointer names the context. -/
  slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase
  /-- The pointer can be read. -/
  slotRead : Span p.readable coreRV64SecpContextSlotBase 8
  /-- The context has its loaded bytes. -/
  context : Mapped coreRV64SecpContextBase coreRV64SecpContextLoaded m
  /-- The context can be read. -/
  contextRead : Span p.readable coreRV64SecpContextBase coreRV64SecpContextLoaded.size

/-- The data that the calls need is clear of the listed ranges. -/
structure Avoids (rs : List (Word × Nat)) : Prop where
  /-- The entry of the global offset table. -/
  got : Clear rs coreRV64SecpContextGOTBase 8
  /-- The pointer. -/
  slot : Clear rs coreRV64SecpContextSlotBase 8
  /-- The context. -/
  context : Clear rs coreRV64SecpContextBase coreRV64SecpContextLoaded.size

variable {p : Permissions} {rs : List (Word × Nat)} {m heap : Memory}

/-- Code and context survive writes to writable ranges elsewhere. -/
theorem Linked.after (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (gap : Avoids rs) : Linked p heap :=
  ⟨fun k => ⟨keep.mapped (fun r mem => codeAway (own r mem) (h.code k).2.2) (h.code k).1,
      (h.code k).2⟩,
    (keep.read gap.got).trans h.got, h.gotRead, (keep.read gap.slot).trans h.slot, h.slotRead,
    keep.mapped gap.context h.context, h.contextRead⟩

end BtcLean.Impl.ISA.RV64.XOnly
