import BtcLean.Impl.ISA.X86.CmpByteReg
import BtcLean.Impl.ISA.X86.EvalDeletionRefresh

/-!
  # The linked byte-comparison branch in FindAndDelete

  R11 runs over the original locking script. RAX runs over
  the signature pattern. Only CL participates in the comparison
  after the script byte is read.

  Checked claims:
  * A mismatch reaches the reader setup without advancing the pointers.
  * Equality advances both pointers before checking the pattern end.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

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

variable {a c : UInt8} {q : Nat → Word} {last : Word} {left right : List UInt8}

private theorem byteEq : (word a.toNat <<< 56 == word c.toNat <<< 56) = true ↔ a = c := by
  have flag := (cmpByteReg_flags (word a.toNat) (word c.toNat)).1
  change some (word a.toNat <<< 56 == word c.toNat <<< 56) = _ at flag
  rw [Option.some.inj flag, beq_iff_eq]
  simp [word, BitVec.truncate, ← UInt8.toBitVec_inj]

/-- The machine chooses the advancing branch exactly when the byte in
the locking script equals the corresponding pattern byte. -/
theorem compareByte (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (pattern : readLE m (r 0) 1 = word a.toNat)
    (scriptByte : readLE m (r 11) 1 = word c.toNat)
    (read : UserSpan p.readable (r 0) 1) (other : UserSpan p.readable (r 11) 1) :
    CheckedArrives p ⟨base + 369, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if a = c then 352 else 377) ∧ t.mem = m ∧ t.fsBase = fs ∧
      ∀ i, i ≠ 1 → t.regs i = r i) := by
  x86_block code
  simp only [zeroAdd, addZero, pattern, scriptByte, byteEq]
  refine ⟨other, read, ?_, _, .refl, ?_, rfl, rfl, ?_⟩
  · split
    · exact (ex.2 352 (by decide +kernel)).1
    exact (ex.2 377 (by decide +kernel)).1
  · split <;> rfl
  intro i hi
  simp [put, hi]

/-- Equal bytes advance both pointers. Reaching the exact end of the
pattern selects the count update and stops the comparison. -/
theorem stepByte (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size) :
    CheckedArrives p ⟨base + 352, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if r 2 = r 0 + 1 then 528 else 369) ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 + 1 ∧ t.regs 11 = r 11 + 1 ∧ ∀ i, i ≠ 0 → i ≠ 11 → t.regs i = r i) := by
  x86_block code
  simp only [beq_iff_eq]
  refine ⟨?_, _, .refl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · split
    · exact (ex.2 528 (by decide +kernel)).1
    exact (ex.2 369 (by decide +kernel)).1
  · split <;> rfl
  intro i low hi
  simp [put, low, hi]

end BtcLean.Impl.ISA.X86.Eval.Deletion
