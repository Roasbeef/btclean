import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Repeated stack spills in checked RV64 prologues

  Each store ends a block. Carry the mapping to the next block by
  extending the frame proof with the checked slot.

  Checked claims:
  * The frame preserves all instruction bytes disjoint from the stack.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base sp : Word}

/-- A framed write leaves disjoint code available for the next checked block. -/
theorem resumeSpill {size : Nat} {code : Array (BitVec 8)}
    {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Text.Mapped base code m) (safe : DisjointRead sp size base code.size)
    (frame : Framed m heap sp size)
    (run : Text.Mapped base code heap →
      Framed m heap sp size → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Preserve a mapped return path across a spill inside its private frame. -/
theorem resumeReturnSpill {size : Nat} {code : Array (BitVec 8)}
    {addr : Word} {regs : Nat → Word} {heap : Memory} {post : State → Prop}
    (mapped : Text.Mapped base code m)
    (safe : DisjointRead sp size base code.size) (frame : Framed m heap sp size)
    (run : Text.Mapped base code heap → Framed m heap sp size →
      RunToRetC (some p) ⟨addr, regs, heap⟩ post) :
    RunToRetC (some p) ⟨addr, regs, heap⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Discharge a spill, extend the frame proof and check the following block. -/
macro "rv_spill " image:ident safe:ident stack:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only
       [$stack:term, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     first | apply resumeSpill $image $safe | apply resumeReturnSpill $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     rv_block current))

end BtcLean.Impl.ISA.RV64
