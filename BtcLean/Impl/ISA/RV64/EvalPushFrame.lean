import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.EvalNumeric

/-!
  # The interpreter frame across an RV64 numeric push

  Both helpers use storage below the interpreter frame. Only the
  temporary at offset 360 changes in the frame. The stack object
  belongs to the caller and may change separately.

  Checked claims:
  * The save area, guard, work vectors and loop slots survive the push.
  * The relocated size factor used by the move is also the factor used
    by the limit check.
  * Clearing the error field leaves the new stack element and payload intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word}
  {m heap out : Memory} {base low sp stack guard canary buf fresh err a : Word} {n : Nat}

/-- The interpreter and its caller reserve these disjoint live regions
while the two allocation calls execute. -/
structure LiveExit (live : Word → Prop) (base sp stack err : Word) : Prop where
  /-- All interpreter bytes belong to the live image. -/
  image : Span live base coreRV64EvalScript.size
  /-- The interpreter reserves its full private frame. -/
  frame : Span live sp 1744
  /-- The stack object is outside the interpreter frame. -/
  away : DisjointRead stack 24 sp 1744
  /-- Inserting an element leaves the guard indirection untouched. -/
  cell : DisjointRead stack 24 (base + 0x6bba48#64) 8
  /-- Inserting an element leaves the size factor untouched. -/
  factor : DisjointRead stack 24 (base + 0x2ab478#64) 8
  /-- A supplied status slot remains live and separate from the
  caller's stack object. -/
  status : err ≠ 0 → Span live err 4 ∧ DisjointRead err 4 stack 24

/-- A protected byte array outside the stack object remains mapped. -/
theorem Preserved.mapped {code : Array (BitVec 8)} {slot : Word}
    (keep : Preserved live low slot stack m out)
    (safe : Outside live low slot a code.size) (apart : DisjointRead stack 24 a code.size)
    (old : Text.Mapped a code m) : Text.Mapped a code out := by
  intro i hi
  have eq := keep _ _ (safe.field i 1 (by omega)) (apart.field i 1 (by omega))
  rw [readByte, readByte] at eq
  apply Eq.trans _ (old i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A word within the interpreter frame outside the 24-byte temporary
survives the combined allocation and insertion. -/
theorem Preserved.slot (keep : Preserved live low (sp + 360) stack m out)
    (reserved : LiveExit live base sp stack err) (top : sp = low + 144)
    (off : Word) (fits : off.toNat + 8 ≤ 1744)
    (apart : off.toNat + 8 ≤ 360 ∨ 384 ≤ off.toNat) :
    readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
  apply keep
  · refine ⟨by simpa using reserved.frame.field off.toNat 8 fits, ?_, ?_⟩
    · intro i hi
      rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
        BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      change 144 ≤ (144 + (off.toNat + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
    · apply DisjointRead.atOffsets
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      change 24 ≤ (2 ^ 64 - 360 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
  · simpa using reserved.away.field off.toNat 8 fits

/-- The stable inputs of the two helpers protect the guard, save area
and null work vector pointers needed by the interpreter epilogue. -/
theorem transfer (frame : ExitFrame p m heap base sp guard canary r)
    (reserved : LiveExit live base sp stack (r 16)) (top : sp = low + 144)
    (safe : Stable live (base + 1318) low (sp + 360) stack guard)
    (key : DisjointRead stack 24 guard 8)
    (image : Text.Mapped base coreRV64EvalScript out)
    (keep : Preserved live low (sp + 360) stack heap out) :
    ExitFrame p m out base sp guard canary r := by
  have slot := keep.slot reserved top
  have cell := safe.cell
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cell
  obtain ⟨read, ptr, gap, sep, valid, word, outside, away⟩ := frame.check
  refine ⟨image, frame.exec, frame.access, frame.aligned, frame.stack, frame.link,
    ⟨read, (keep _ _ cell reserved.cell).trans ptr, gap, sep, valid,
      (keep _ _ safe.key key).trans word, outside, away⟩,
    frame.saved, ?_, frame.out, ?_, ?_, ?_⟩
  · intro off lo hi
    exact (slot off hi (by omega)).trans (frame.kept off lo hi)
  · exact (slot _ (by decide) (by decide)).trans frame.alt
  · exact (slot _ (by decide) (by decide)).trans frame.last
  · exact (slot _ (by decide) (by decide)).trans frame.empty

/-- The same relocated word supplies the inverse of three in the stack
helper and the interpreter. It survives the two calls and their writes. -/
theorem factor (reserved : LiveExit live base sp stack err)
    (safe : Stable live (base + 1318) low (sp + 360) stack guard)
    (mapped : Text.Mapped (base + 1318 + -0x1a28 + 0x2ac97a#64) coreRV64InverseThree heap)
    (read : DataAccess p.readable (base + 1318 + -0x1a28 + 0x2ac97a#64) 8)
    (keep : Preserved live low (sp + 360) stack heap out) :
    Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree out ∧
    DataAccess p.readable (base + 0x2ab478#64) 8 := by
  have region := safe.inv
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at region mapped read
  exact ⟨keep.mapped region reserved.factor mapped, read⟩

/-- The status write preserves the stack object, the new element and
each byte of its payload when all three are disjoint from the error field. -/
theorem clearStack {data : List UInt8} {capacity : Word}
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds m fresh buf capacity data)
    (apart : err ≠ 0 → DisjointRead err 4 stack 24 ∧ DisjointRead err 4 fresh 24 ∧
      DisjointRead err 4 buf data.length) :
    Output.Header (clearError err m) stack fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds (clearError err m) fresh buf capacity data := by
  by_cases absent : err = 0
  · rw [clearError, ite_eq_left absent]
    exact ⟨header, item⟩
  obtain ⟨vec, dst, bytes⟩ := apart absent
  have frame : Scan.Framed m (clearError err m) err 4 := by
    intro a n safe
    exact clearError_read (fun _ => safe)
  exact ⟨header.after (fun i hi => frame _ _ (vec.field i 8 hi)),
    item.1.after (fun i hi => frame _ _ (dst.field i 8 hi)),
    fun i hi => (frame.byte bytes hi).trans (item.2 i hi)⟩

/-- Each of the sixteen positive small integers has a one-byte encoding
equal to its value. -/
theorem encode_positive (pos : 0 < n) (bound : n ≤ 16) :
    Script.ScriptNum.encode n = [UInt8.ofNat n] := by
  interval_cases n <;> decide +kernel

/-- The live status slot is disjoint from the stack element and the byte
because the two allocations were fresh at their respective calls. -/
theorem clearNumber (pos : 0 < n) (bound : n ≤ 16)
    (reserved : LiveExit live base sp stack err)
    (byte : Number.Allocation live p buf)
    (element : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds m fresh buf (buf + 1) (Script.ScriptNum.encode n)) :
    Output.Header (clearError err m) stack fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds (clearError err m) fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
  apply clearStack header item
  intro present
  obtain ⟨span, gap⟩ := reserved.status present
  rw [encode_positive pos bound]
  exact ⟨gap, element.1.apart (span.mono (fun _ h => .inl h)), byte.1.apart span⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
