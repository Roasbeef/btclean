import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.RV64.DeletionState
import BtcLean.Impl.ISA.RV64.RecordCursorFits
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # The current script of the btcd engine in x86-64 memory

  The verifier takes its script code from four fields of the engine and one
  row of the script table.

  Checked claims:
  * These inputs of a routine lie outside its own frame.
  * They are the same after the steps of the routine.
  * The script code after the last separator can be read.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The fields of the engine at `vm` that give the script code. -/
structure ScriptAt (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (vm : Word)
    (cur : Cursor) (script : List UInt8) : Prop where
  /-- The fields can be read. -/
  fields : Source p H a m (vm + 128) 48
  /-- The array of scripts. -/
  table : readLE m (vm + 128) 8 = cur.table ∧ readLE m (vm + 128 + 8) 8 = word cur.count
  /-- The current script and the last separator. -/
  place : readLE m (vm + 128 + 24) 8 = word cur.index ∧ readLE m (vm + 128 + 40) 8 = word cur.sep
  /-- The slice record of the current script can be read. -/
  span : Source p H a m cur.record 24
  /-- Its words. -/
  slice : readLE m cur.record 8 = cur.text ∧ readLE m (cur.record + 8) 8 = word script.length ∧
    readLE m (cur.record + 16) 8 = word cur.cap
  /-- The bytes of the script. -/
  bytes : Source p H a m cur.text script.length ∧ Stored cur.text script m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m start : Memory} {vm g : Word}
  {cur : Cursor} {script : List UInt8} {k d top : Nat} {I : Word → Prop}

/-- The script of a routine is an input below its frame. -/
theorem ScriptAt.within (h : ScriptAt p H a m vm cur script) (f : GoFrame p H a g I start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    ScriptAt p H (a.callee k d top) m vm cur script :=
  { h with
    fields := h.fields.callee f.held deep fits
    span := h.span.callee f.held deep fits
    bytes := ⟨h.bytes.1.callee f.held deep fits, h.bytes.2⟩ }

/-- The steps of a routine keep the script. -/
theorem ScriptAt.after {L : Layout} {sp : Word} {depth cost : Nat} {l : Segwit.Fields}
    {heap : Memory} (h : ScriptAt p H ⟨sp, depth, L.top⟩ m vm cur script)
    (k : Kept p H L sp g depth I start m l cost heap) :
    ScriptAt p H ⟨sp, depth, L.top⟩ heap vm cur script := by
  have first {src : Word} {n : Nat} (s : Source p H ⟨sp, depth, L.top⟩ m src n) (le : 8 ≤ n) :
      readLE heap src 8 = readLE m src 8 := by
    have same := k.load s 0 8 (by omega)
    rwa [BitVec.add_zero] at same
  exact {
    fields := k.source h.fields
    table := ⟨(first h.fields (by decide)).trans h.table.1,
      (k.load h.fields 8 8 (by decide)).trans h.table.2⟩
    place := ⟨(k.load h.fields 24 8 (by decide)).trans h.place.1,
      (k.load h.fields 40 8 (by decide)).trans h.place.2⟩
    span := k.source h.span
    slice := ⟨(first h.span (by decide)).trans h.slice.1,
      (k.load h.span 8 8 (by decide)).trans h.slice.2.1,
      (k.load h.span 16 8 (by decide)).trans h.slice.2.2⟩
    bytes := ⟨k.source h.bytes.1, fun i hi => (k.same h.bytes.1 i hi).trans (h.bytes.2 i hi)⟩ }

/-- The script code can be read. -/
theorem ScriptAt.code (h : ScriptAt p H a m vm cur script) (fits : cur.Fits script) :
    Source p H a m cur.src (script.drop cur.sep).length ∧
      Stored cur.src (script.drop cur.sep) m := by
  have size := List.length_drop (i := cur.sep) (l := script)
  have cut := fits.cut
  have room := fits.room
  unfold Cursor.src
  split
  · have none {P : Word → Prop} : Span P cur.text (script.drop cur.sep).length :=
      ⟨by have := cur.text.isLt; omega, fun i hi => by omega⟩
    exact ⟨⟨none, none, none⟩, fun i hi => by omega⟩
  have inner {P : Word → Prop} (s : Span P cur.text script.length) :
      Span P (cur.text + word cur.sep) (script.drop cur.sep).length := by
    rw [size]
    exact s.field _ _ (by omega)
  refine ⟨⟨inner h.bytes.1.1, inner h.bytes.1.2.1, inner h.bytes.1.2.2⟩, fun i hi => ?_⟩
  rw [List.getElem_drop, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h.bytes.2 _ (by omega)

end BtcLean.Impl.ISA.X86.SigParse
