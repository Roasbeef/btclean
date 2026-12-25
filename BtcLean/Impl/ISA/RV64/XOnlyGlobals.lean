import BtcLean.Impl.ISA.RV64.XOnlyMapped
import BtcLean.Impl.ISA.StackNested

/-!
  # The global data read by RV64 XOnlyPubKey

  Every method reads the stack guard through the global offset table. The
  calls to libsecp256k1 also need the linked code and the static context.
  All of this lies outside the stack block of the caller.

  Checked claims:
  * The data passes to each nested call and survives every write in the
    block.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open StackBlock (Away Foreign Nested Within spots)

/-- The linked data for a routine with the stack block `z` around `sp`.
The stack guard is at `cell`. -/
structure Globals (p : Permissions) (z : Word × Nat) (sp cell : Word) (m : Memory) : Prop where
  /-- The code of libsecp256k1 and its context are mapped. -/
  linked : Linked p m
  /-- The entry of the global offset table lies outside the block. -/
  table : Away z sp coreRV64SecpContextGOTBase 8
  /-- So does the pointer to the context. -/
  slot : Away z sp coreRV64SecpContextSlotBase 8
  /-- So does the context. -/
  context : Away z sp coreRV64SecpContextBase coreRV64SecpContextLoaded.size
  /-- The entry for the guard is a caller range. -/
  got : Foreign p.readable z sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE m 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign p.readable z sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0

variable {p : Permissions} {z y : Word × Nat} {sp cell d : Word} {m heap : Memory}
  {rs os : List (Word × Nat)}

/-- The data serves each nested call. -/
theorem Globals.nested (h : Globals p z sp cell m) (fit : Nested z y d) :
    Globals p y (sp + d) cell m :=
  ⟨h.linked, h.table.nested fit, h.slot.nested fit, h.context.nested fit, h.got.nested fit,
    h.gotEntry, h.guard.nested fit, h.round⟩

/-- The data survives writes to writable ranges elsewhere. -/
theorem Globals.survive (h : Globals p z sp cell m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (avoid : Avoids rs) (got : Clear rs 0xd04a98 8)
    (guard : Clear rs cell 8) : Globals p z sp cell heap ∧ readLE heap cell 8 = readLE m cell 8 :=
  ⟨{ h with
      linked := h.linked.after keep own avoid
      gotEntry := (keep.read got).trans h.gotEntry }, keep.read guard⟩

/-- The data survives writes to writable ranges in the block. -/
theorem Globals.after (h : Globals p z sp cell m) (keep : Changes (spots sp os) m heap)
    (own : ∀ r ∈ spots sp os, Span p.writable r.1 r.2) (fit : Within z os) :
    Globals p z sp cell heap ∧ readLE heap cell 8 = readLE m cell 8 :=
  h.survive keep own ⟨h.table.clear fit, h.slot.clear fit, h.context.clear fit⟩
    (h.got.2.clear fit) (h.guard.2.clear fit)

end BtcLean.Impl.ISA.RV64.XOnly
