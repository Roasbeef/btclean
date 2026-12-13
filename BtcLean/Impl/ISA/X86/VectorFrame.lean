import BtcLean.Impl.ISA.X86.EvalVersion
import BtcLean.Impl.ISA.Core.Output

/-!
  # Common stack operations in the linked x86-64 vector helpers

  Both insertion helpers save the six SysV registers below the incoming
  stack pointer. They also preserve the words of the caller's vector
  header outside that frame.

  Checked claims:
  * A header outside the private frame survives every framed store.
  * Intermediate stores preserve the mapping used for the next block.
-/

namespace BtcLean.Impl.ISA.X86.VectorFrame

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory}
  {base sp fs vec start last cap : Word} {size : Nat} {code : Array (BitVec 8)}

/-- The begin, end and capacity words all lie outside the private frame. -/
theorem header (frame : Framed m heap sp size) (apart : DisjointRead sp size vec 24)
    (h : Output.Header m vec start last cap) : Output.Header heap vec start last cap :=
  h.after (fun i hi => frame _ _ (apart.field i 8 hi))

/-- After a private store the same symbol and frame suffice to prove
the next checked block. -/
theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped base code m) (safe : DisjointRead sp size base code.size)
    (frame : Framed m heap sp size)
    (run : Mapped base code heap →
      Framed m heap sp size → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Simplify the zero base in the decoded effective address. -/
theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- Simplify an absent displacement in the decoded effective address. -/
theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- Collect concrete displacements from the entry stack pointer. -/
macro "x86_frame " stack:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$stack:term, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd])

/-- Check the current save and resume block execution with a mapped image. -/
macro "x86_save " image:ident safe:ident stack:ident write:ident : tactic =>
  `(tactic|
    (x86_frame $stack
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

end BtcLean.Impl.ISA.X86.VectorFrame
