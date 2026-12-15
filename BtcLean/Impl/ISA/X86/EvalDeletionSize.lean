import BtcLean.Impl.ISA.X86.EvalDeletionMeasure

/-!
  # Selecting the actual push length in FindAndDelete

  An inline pattern uses its direct size. The above condition
  selects the field with the bias removed for a larger pattern.

  Checked claims:
  * The linked comparison and conditional move recover the logical length.
  * A nonempty pattern reaches the first inline script read.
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

/-- The linked comparison selects the direct field through 28 bytes and
the reduced count otherwise. A positive size continues the scan. -/
theorem nonempty (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (positive : 0 < n) (limit : n ≤ 523)
    (raw : h = if n ≤ 28 then n else n + 29)
    (r0 : r 0 = word h) (r2 : r 2 = ((word h + -29).truncate 32).zeroExtend 64) :
    CheckedArrives p ⟨base + 49, r, .compare false (word h) 28, m, fs⟩ (fun t =>
      t.pc = base + 60 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = word n ∧
      t.regs 4 = r 4 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6) := by
  x86_block code 52
  have small : h ≤ 784 := by split at raw <;> omega
  have selected : (if (!(decide ((word h).toNat < (28 : Word).toNat) ||
      word h == (28 : Word))) = true then r 2 else r 0) = word n := by
    have size : (word h).toNat = h := by simp only [word, BitVec.toNat_ofNat]; omega
    have cmp : (!(decide ((word h).toNat < (28 : Word).toNat) ||
        word h == (28 : Word))) = true ↔ 28 < h := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj, size, show (28 : Word).toNat = 28 from rfl]
      omega
    simp only [cmp]
    split at raw
    · rw [ite_eq_right (by omega), r0, raw]
    · rw [ite_eq_left (by omega), r2, raw, ← (Spend.signatureBiased limit).1,
        BitVec.add_assoc]
      simpa using (Spend.signatureWord (show n ≤ 784 by omega)).1
  simp only [(Spend.signatureWord small).1, show ((28 : Word).truncate 32).zeroExtend 64 =
    (28 : Word) from rfl, selected, (Spend.signatureWord (show n ≤ 784 by omega)).1]
  x86_block code
  have nz : word n ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    change n % 2 ^ 64 = 0 at this
    omega
  simp only [(Spend.signatureWord (show n ≤ 784 by omega)).1, beq_iff_eq, ite_eq_right nz]
  exact ⟨(ex.2 60 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
