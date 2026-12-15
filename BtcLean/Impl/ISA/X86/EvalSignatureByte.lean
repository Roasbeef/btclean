import BtcLean.Impl.ISA.X86.EvalSignatureCount

/-!
  # A checked signature byte transfer

  The byte loop has the same instructions for the direct and
  indirect destinations. Each iteration reads a selected byte
  from the original signature vector and writes it after the header.

  Checked claims:
  * Both single-byte accesses lie within the supplied ranges.
  * The last iteration reaches +194 and every earlier one returns to +176.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The indexed load and store copy exactly one signature byte.
The unsigned index advances to the next byte or the epilogue. -/
theorem payloadByte {i : Nat}
    (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (src : r 12 = data) (dest : r 5 = atByte)
    (index : r 0 = word i) (count : r 1 = word n)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable atByte n)
    (bound : n ≤ 520) (hi : i < n) :
    CheckedArrives p ⟨base + 176, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if i + 1 = n then 194 else 176) ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 m (atByte + word i) (readLE m (data + word i) 1) ∧
      t.regs 4 = r 4 ∧ t.regs 3 = r 3 ∧ t.regs 5 = atByte ∧
      t.regs 12 = data ∧ t.regs 0 = word (i + 1) ∧ t.regs 1 = word n) := by
  x86_block code
  simp only [src, dest, index, zeroAdd, addZero]
  refine ⟨read.field i 1 hi, write.field i 1 hi, ?_⟩
  have safe := (Payload.textAway write ex).storeField i 1 hi
  have written := code.afterStore 1 (readLE m (data + word i) 1) safe
  x86_block written
  rw [index, Core.Copy.succWord, count]
  by_cases last : i + 1 = n
  · rw [last, ite_eq_right (by simp)]
    exact ⟨(ex.2 194 (by decide +kernel)).1, _, .refl,
      by simp, rfl, rfl, rfl, rfl, dest, src, rfl, count⟩
  have ne : word (i + 1) ≠ word n :=
    Ne.symm (mt (Core.Copy.word_eq (by omega) hi).mp (Ne.symm last))
  rw [ite_eq_left (by simpa using ne)]
  exact ⟨(ex.2 176 (by decide +kernel)).1, _, .refl,
    by simp [last], rfl, rfl, rfl, rfl, dest, src, rfl, count⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
