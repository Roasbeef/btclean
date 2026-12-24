import BtcLean.Impl.ISA.RV64.ExecuteDerRecord
import BtcLean.Impl.ISA.RV64.ExecuteParseSlice
import BtcLean.Impl.ISA.RV64.ExecuteParserSaved
import BtcLean.Impl.ISA.RV64.ExecuteRecordClear
import BtcLean.Impl.ISA.RV64.ExecuteRecordFill
import BtcLean.Impl.ISA.RV64.ExecuteRecordReturn
import BtcLean.Impl.ISA.RV64.ParserRun
import BtcLean.Impl.ISA.RV64.RecordCursorFits

/-!
  # The script fields of the RV64 script engine

  The verifier takes its script code from three fields of the engine and one
  row of the script table.

  Checked claims:
  * The facts pass to a callee, and every step keeps them.
  * The script code can be read.
  * An error value stays the same in every later step.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Spend (Parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

/-- The fields of the engine that give the script code. -/
structure Cursor.At (cur : Cursor) (p : Permissions) (H : GoHeap) (a : StackArea) (vm : Word)
    (script : List UInt8) (m : Memory) : Prop where
  /-- The fields can be read. -/
  fields : Span (a.Input p H m) (vm + 128) 48
  /-- The array of scripts. -/
  scripts : readLE m (vm + 128) 8 = cur.table ∧ readLE m (vm + 136) 8 = word cur.count
  /-- The current script and the last separator. -/
  place : readLE m (vm + 152) 8 = word cur.index ∧ readLE m (vm + 168) 8 = word cur.sep
  /-- The slice record can be read. -/
  span : Span (a.Input p H m) cur.record 24
  /-- Its words. -/
  slice : readLE m cur.record 8 = cur.text ∧ readLE m (cur.record + 8) 8 = word script.length ∧
    readLE m (cur.record + 16) 8 = word cur.cap
  /-- The bytes of the script. -/
  bytes : Bytes p H a m cur.text script

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm : Word} {flags : Script.Flags} {q : Args} {cur : Cursor}
  {sig key script : List UInt8} {method : UInt8} {m heap out : Memory}
  {spent more k d n off width : Nat} {s t : State} {answer : Parsed} {tag value : Word}

/-- The facts pass to a callee. -/
theorem Cursor.At.callee (h : cur.At p H a vm script m) (held : a.Held p H)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    cur.At p H (a.callee k d n) vm script m where
  fields := h.fields.mono fun _ h => h.callee held deep fits
  scripts := h.scripts
  place := h.place
  span := h.span.mono fun _ h => h.callee held deep fits
  slice := h.slice
  bytes := h.bytes.callee held deep fits

/-- Every step keeps the facts. -/
theorem Cursor.At.after (h : cur.At p H a vm script m) (step : a.Step H spent m heap) :
    cur.At p H a vm script heap := by
  have field (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (vm + (128 + BitVec.ofNat 64 off)) 8 =
        readLE m (vm + (128 + BitVec.ofNat 64 off)) 8 := by
    rw [← BitVec.add_assoc]
    exact step.read (h.fields.field off 8 fits)
  have entry (off : Nat) (fits : off + 8 ≤ 24) := step.read (h.span.field off 8 fits)
  have first := entry 0 (by decide)
  rw [show cur.record + BitVec.ofNat 64 0 = cur.record from BitVec.add_zero _] at first
  exact {
    fields := h.fields.mono fun _ h => h.after step
    scripts := ⟨(field 0 (by decide)).trans h.scripts.1, (field 8 (by decide)).trans h.scripts.2⟩
    place := ⟨(field 24 (by decide)).trans h.place.1, (field 40 (by decide)).trans h.place.2⟩
    span := h.span.mono fun _ h => h.after step
    slice := ⟨first.trans h.slice.1, (entry 8 (by decide)).trans h.slice.2.1,
      (entry 16 (by decide)).trans h.slice.2.2⟩
    bytes := h.bytes.after step }

/-- The script code can be read. -/
theorem Cursor.At.code (h : cur.At p H a vm script m) (fits : cur.Fits script) :
    Bytes p H a m cur.src (script.drop cur.sep) := by
  have size := List.length_drop (i := cur.sep) (l := script)
  have cut := fits.cut
  have room := fits.room
  unfold Cursor.src
  split
  · refine ⟨⟨by have := h.bytes.1.1; omega, fun i hi => by omega⟩, fun i hi => by omega⟩
  refine ⟨by rw [size]; exact h.bytes.1.field _ _ (by omega), fun i hi => ?_⟩
  rw [List.getElem_drop, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h.bytes.2 _ (by omega)

/-- Writes to a part of the frame are a step that costs nothing. -/
theorem framed_step (held : a.Held p H) (framed : Framed m heap (a.sp + word off) n)
    (fits : off + n ≤ a.top) : a.Step H 0 m heap := .stack held fun x away => by
  have eq := framed.byte (a := x) (n := 1) (i := 0) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
    exact held.off_high away fits) (by decide)
  rwa [show x + word 0 = x from BitVec.add_zero _] at eq

/-- A callee leaves the words of the frame above its arguments alone. -/
theorem above_read (step : (a.callee k d n).Step H spent m heap) (held : a.Held p H)
    (used : a.Used H m) (deep : k + d ≤ a.depth) (low : n ≤ k + off)
    (high : off + width ≤ a.top) :
    readLE heap (a.sp + word off) width = readLE m (a.sp + word off) width := by
  have eq := read_copied (dst := a.sp + word off) (src := a.sp + word off) (size := width)
    (off := 0) (n := width) (m := m) (heap := heap) (fun i hi => by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact step.above held used deep (by omega) (by omega)) (by omega)
  simpa [word] using eq

/-- A new object belongs to the inputs of the next steps. -/
theorem Fresh.input {x : Word} (fresh : Fresh p H m heap x) (held : a.Held p H)
    (used : a.Used H m) : a.Input p H heap x :=
  ⟨fresh.read, used.free_off held fresh.free, GoHeap.fresh_safe used.whole fresh.free fresh.live⟩

/-- An error value is new since an earlier memory as well. -/
theorem Issue.since {first : Memory} (issue : Issue p H answer tag value m heap)
    (grown : H.Grown spent first m) : Issue p H answer tag value first heap := by
  cases answer with
  | encoding failure => exact Outcome.since (failure := some failure) issue grown
  | malformed => exact issue
  | ready => exact issue

/-- Every step keeps an error value. -/
theorem Issue.after (issue : Issue p H answer tag value m heap) (held : a.Held p H)
    (used : a.Used H m) (step : a.Step H spent heap out) :
    Issue p H answer tag value m out := by
  cases answer with
  | encoding failure =>
    obtain ⟨tag, aligned, span, words⟩ := issue
    have input := span.mono fun _ h => h.input held used
    have at_ (off : Nat) (fits : off + 8 ≤ 24) := step.read (input.field off 8 fits)
    have first := at_ 0 (by decide)
    rw [show value + BitVec.ofNat 64 0 = value from BitVec.add_zero _] at first
    exact ⟨tag, aligned, span.mono fun _ h => ⟨h.read, h.free, step.grown.live _ h.live⟩,
      first.trans words.1, (at_ 8 (by decide)).trans words.2.1,
      (at_ 16 (by decide)).trans words.2.2⟩
  | malformed => exact issue
  | ready => exact issue

end BtcLean.Impl.ISA.RV64.SigParse
