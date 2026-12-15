import BtcLean.Impl.ISA.X86.EvalDeletionCompared

/-!
  # Measuring the pattern against the remaining locking script

  A direct prevector exposes its physical count. For an allocated
  pattern the code subtracts the storage bias. Even at the first
  cursor such a pattern exceeds the entire locking script.

  Checked claims:
  * The two cursor registers measure the same nonnegative remainder.
  * The representation tag selects the count used by the next test.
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

variable {cursor : Word} {k : Nat}

/-- The two live input pointers give a remaining count of at most 25.
Only an inline pattern can proceed to the direct comparison. -/
theorem compareSize (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (pat : r 14 = data) (endPtr : r 15 - cursor = word k)
    (read : UserSpan p.readable (sp + 72) 8)
    (readSize : UserSpan p.readable (data + 28) 4)
    (pos : readLE m (sp + 72) 8 = cursor)
    (size : readLE m (data + 28) 4 = word h)
    (remaining : k ≤ 25) (limit : n ≤ 523)
    (kind : h = if n ≤ 28 then n else n + 29) :
    CheckedArrives p ⟨base + 265, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n ≤ 28 then 562 else 306) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 3 = cursor ∧ t.regs 5 = word k ∧
      t.regs 12 = word k ∧ t.regs 13 = r 13 ∧ t.regs 14 = data ∧ t.regs 15 = r 15 ∧
      t.regs 7 = word h ∧ t.regs 6 = word h ∧ t.regs 10 = data + word h ∧
      (28 < n → t.regs 8 = word n)) := by
  have small : h ≤ 784 := by split at kind <;> omega
  have cmp : (decide ((word h).toNat < (28 : Word).toNat) || word h == (28 : Word)) =
      true ↔ n ≤ 28 := by
    have size' : (word h).toNat = h := by simp only [word, BitVec.toNat_ofNat]; omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, size',
      show (28 : Word).toNat = 28 from rfl]
    split at kind <;> omega
  x86_block code
  simp only [rsp, pat, addZero, zeroAdd, size, pos, (Spend.signatureWord small).1,
    endPtr, (Spend.signatureWord (show k ≤ 784 by omega)).2,
    show ((28 : Word).truncate 32).zeroExtend 64 = (28 : Word) from rfl, cmp]
  refine ⟨readSize, read, ?_, _, .refl, ?_, rfl, rfl, rsp, rfl, rfl, rfl, rfl, pat, rfl,
    rfl, rfl, ?_, ?_⟩
  · split
    · exact (ex.2 562 (by decide +kernel)).1
    exact (ex.2 306 (by decide +kernel)).1
  · split <;> rfl
  · rfl
  intro big
  change ((word h + -29).truncate 32).zeroExtend 64 = word n
  rw [kind, ite_eq_right (by omega), ← (Spend.signatureBiased limit).1, BitVec.add_assoc]
  simpa using (Spend.signatureWord (show n ≤ 784 by omega)).1

end BtcLean.Impl.ISA.X86.Eval.Deletion
