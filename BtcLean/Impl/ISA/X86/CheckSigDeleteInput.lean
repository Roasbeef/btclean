import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.X86.CheckSigDeleteBlock

/-!
  # The two inputs of FindAndDelete on x86-64

  FindAndDelete receives the script and the pattern as script objects of
  its caller. Both stay as they are until the scan is over.

  Checked claims:
  * At any point of the scan both objects still hold their bytes.
  * Every part of the script can be copied to the new one.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start : Memory} {fs sp obj data : Word} {mine news : List (Word × Nat)}
  {k n q cap : Nat} {bytes : List UInt8}

/-- A script object of the caller. -/
structure DeleteInput (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine : List (Word × Nat)) (sp obj data : Word) (cap : Nat) (bytes : List UInt8) :
    Prop where
  /-- The object at the start. -/
  object : HeapScript start obj data cap bytes
  /-- It is on the stack. -/
  inside : Part (obj, 32) S
  /-- It is not in the frame. -/
  away : Apart (deleteRange sp) (obj, 32)
  /-- Its block is one of the caller's. -/
  block : ∀ b ∈ scriptBlocks data cap, b ∈ mine
  /-- The caller's storage at the start. -/
  work : ∃ k, HeapWork H S base start mine k

/-- The contents are on the stack or in a block, outside the frame. -/
theorem DeleteInput.place (h : DeleteInput H S base start mine sp obj data cap bytes)
    (frame : StackFrame S 4112 192 sp) :
    (∃ b ∈ S :: mine, Part (data, bytes.length) b) ∧
      Apart (deleteRange sp) (data, bytes.length) := by
  rcases h.object.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · have part : Part (data, bytes.length) (data, 32) := .head (by omega)
    exact ⟨⟨S, by simp, part.trans h.inside⟩, h.away.mono_right part⟩
  · obtain ⟨k, work⟩ := h.work
    have own := h.block (data, cap) (by simp [scriptBlocks_some some])
    have part : Part (data, bytes.length) (data, cap) := .head block.fits
    exact ⟨⟨_, by simp [own], part⟩,
      (((work.away _ own).mono part).mono_right frame.inside).symm⟩

/-- The object is unchanged during the scan. -/
theorem DeleteInput.now (h : DeleteInput H S base start mine sp obj data cap bytes)
    (frame : StackFrame S 4112 192 sp) (trail : HeapTrail H [deleteRange sp] start m news) :
    HeapScript m obj data cap bytes := by
  obtain ⟨inside, away⟩ := h.place frame
  obtain ⟨k, work⟩ := h.work
  exact h.object.keeps trail.keeps (work.owned (r := (obj, 32)) ⟨S, by simp, h.inside⟩)
    (work.owned (r := (data, bytes.length)) inside) (.single h.away.reads) (.single away.reads)

/-- The object can be read. -/
theorem DeleteInput.access (h : DeleteInput H S base start mine sp obj data cap bytes)
    (ses : Session p H lib S base fs) : UserSpan p.readable obj 32 :=
  span_part ses.read h.inside (by norm_num)

/-- Its contents can be read. -/
theorem DeleteInput.contents (h : DeleteInput H S base start mine sp obj data cap bytes)
    (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp) :
    UserSpan p.readable data bytes.length := by
  obtain ⟨k, work⟩ := h.work
  exact ses.readable work (r := (data, bytes.length)) (h.place frame).1
    (by have := h.object.short; dsimp only; omega)

/-- Any part of the contents can be kept. -/
theorem DeleteInput.part (h : DeleteInput H S base start mine sp obj data cap bytes)
    (frame : StackFrame S 4112 192 sp) (fit : q + n ≤ bytes.length) :
    DeleteKept H S start mine sp (data + word q) ((bytes.drop q).take n) := by
  obtain ⟨⟨b, own, inside⟩, away⟩ := h.place frame
  obtain ⟨k, work⟩ := h.work
  have short := h.object.short
  have len : ((bytes.drop q).take n).length = n := by
    rw [List.length_take, List.length_drop]
    omega
  have part : Part (data + word q, n) (data, bytes.length) :=
    .at_ (s := (data, bytes.length)) _ n (by rw [Counts.value (by omega)]; exact fit)
  refine ⟨?_, ?_, ?_, ?_, by omega⟩ <;> rw [len]
  · exact ⟨b, own, part.trans inside⟩
  · exact away.mono_right part
  · exact work.owned (r := (data + word q, n)) ⟨b, own, part.trans inside⟩
  · exact slice_part h.object.bytes fit (by omega)

end BtcLean.Impl.ISA.X86.CheckSig
