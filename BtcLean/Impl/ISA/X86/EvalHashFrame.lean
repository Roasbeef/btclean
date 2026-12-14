import BtcLean.Impl.ISA.X86.EvalHashCall

/-!
  # The x86-64 digest request footprint

  The call link and three temporary header words are the only
  interpreter stores before operator new. The checked readbacks
  retain the occupied stack and the remaining locking script.

  Checked claims:
  * The digest header has three null pointers at allocation.
  * Reads outside the temporary header and the pushed link survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {a : Word} {n : Nat}

private theorem frame : Framed m (cleared m sp) (sp + 960#64) 24 := by
  intro a k gap
  have last := gap.storeField 16 8 (by decide)
  have mid := gap.storeField 8 8 (by decide)
  have first := gap.storeField 0 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at last mid first
  rw [cleared, mid.read_store, first.read_store, last.read_store]

/-- The three result words are zero when operator new is called. -/
theorem Requested.empty (h : Requested p bias sp fs old s t) :
    Output.Header t.mem (sp + 960#64) 0 0 0 := by
  rw [h.state]
  refine Output.Header.after ?_ fun i hi =>
    (((Payload.spareLink sp).field 960 24 (by decide)).field i 8 hi).read_store _ _
  simp only [Output.Header, cleared, BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- A read avoiding the three header stores and the link has its
value at the start of the hash handler. -/
theorem Requested.readAt (h : Requested p bias sp fs old s t)
    (link : DisjointRead (sp - 8) 8 a n) (temp : DisjointRead (sp + 960#64) 24 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  rw [h.state, link.read_store]
  exact frame _ _ temp

/-- Every byte outside the interpreter frame and pushed link is unchanged. -/
theorem Requested.byte {i : Nat} (h : Requested p bias sp fs old s t)
    (link : DisjointRead (sp - 8) 8 a n) (gap : DisjointRead sp 1848 a n) (hi : i < n) :
    t.mem (a + word i) = s.mem (a + word i) := by
  rw [h.state]
  have pushed : Framed (cleared s.mem sp) (storeLE 8 (cleared s.mem sp) (sp - 8)
      (bias + coreAMD64EvalScriptBase + 2675)) (sp - 8) 8 :=
    fun _ _ safe => safe.read_store _ _
  exact (pushed.byte link hi).trans (frame.byte (gap.storeField 960 24 (by decide)) hi)

end BtcLean.Impl.ISA.X86.Eval.Hash
