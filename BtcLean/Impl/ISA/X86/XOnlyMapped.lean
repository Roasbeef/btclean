import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.X86.WitnessHashCall
import BtcLean.Impl.ISA.X86.XOnlyAvoids
import BtcLean.Impl.ISA.X86.XOnlyService

/-!
  # The secp256k1 code and its static context for x86-64 XOnlyPubKey

  Core passes the static verification context to every call. A pointer in
  the data segment names it.

  Checked claims:
  * Writes to writable ranges that avoid the pointer and the context
    preserve the code and the context.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Eval.WitnessHash (codeAway)

/-- The four functions, the pointer and the context. -/
structure Linked (p : Permissions) (m : Memory) : Prop where
  /-- The functions are mapped and executable. -/
  code : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- The pointer names the context. -/
  slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase
  /-- The pointer can be read. -/
  slotRead : UserSpan p.readable coreAMD64SecpContextSlotBase 8
  /-- The context has its loaded bytes. -/
  context : Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded m
  /-- The context can be read. -/
  contextRead : UserSpan p.readable coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size

variable {p : Permissions} {rs : List (Word × Nat)} {m heap : Memory}

/-- Code and context survive writes to writable ranges elsewhere. -/
theorem Linked.after (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) (gap : Avoids rs) : Linked p heap :=
  ⟨fun k => ⟨keep.mapped (fun r mem => codeAway (own r mem) (h.code k).2) (h.code k).1,
      (h.code k).2⟩,
    (keep.read gap.slot).trans h.slot, h.slotRead, keep.mapped gap.context h.context,
    h.contextRead⟩

end BtcLean.Impl.ISA.X86.XOnly
