import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.HasherRoutine
import BtcLean.Impl.ISA.X86.XOnlyMapped

/-!
  # The global data read by x86-64 XOnlyPubKey

  Every method reads the stack guard of the thread. The calls to
  libsecp256k1 also need the linked code and the static context. All of
  this lies outside the stack block of the caller.

  Checked claims:
  * The data passes to each nested call and survives every write in the
    block.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Hasher (user)
open StackBlock (Away Foreign Nested Within spots)

/-- The linked data for a routine with the stack block `z` around `sp`. -/
structure Globals (p : Permissions) (z : Word × Nat) (sp fs : Word) (m : Memory) : Prop where
  /-- The code of libsecp256k1 and its context are mapped. -/
  linked : Linked p m
  /-- The pointer to the context lies outside the block. -/
  slot : Away z sp coreAMD64SecpContextSlotBase 8
  /-- So does the context. -/
  context : Away z sp coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size
  /-- The stack guard is a caller range. -/
  guard : Foreign (user p) z sp (fs + 40#64) 8

variable {p : Permissions} {z y : Word × Nat} {sp fs d : Word} {m heap : Memory}
  {rs os : List (Word × Nat)}

/-- The data serves each nested call. -/
theorem Globals.nested (h : Globals p z sp fs m) (fit : Nested z y d) :
    Globals p y (sp + d) fs m :=
  ⟨h.linked, h.slot.nested fit, h.context.nested fit, h.guard.nested fit⟩

/-- The data survives writes to writable ranges elsewhere. -/
theorem Globals.survive (h : Globals p z sp fs m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) (avoid : Avoids rs)
    (guard : Clear rs (fs + 40#64) 8) :
    Globals p z sp fs heap ∧ readLE heap (fs + 40#64) 8 = readLE m (fs + 40#64) 8 :=
  ⟨{ h with linked := h.linked.after keep own avoid }, keep.read guard⟩

/-- The data survives writes to writable ranges in the block. -/
theorem Globals.after (h : Globals p z sp fs m) (keep : Changes (spots sp os) m heap)
    (own : ∀ r ∈ spots sp os, UserSpan p.writable r.1 r.2) (fit : Within z os) :
    Globals p z sp fs heap ∧ readLE heap (fs + 40#64) 8 = readLE m (fs + 40#64) 8 :=
  h.survive keep own ⟨h.slot.clear fit, h.context.clear fit⟩ (h.guard.2.clear fit)

end BtcLean.Impl.ISA.X86.XOnly
