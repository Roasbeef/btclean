import BtcLean.Impl.ISA.X86.EvalDeletionEntry

/-!
  # Sizing a retained script fragment

  The range between RBX and the cursor is empty at the first
  pass and otherwise holds a parsed token. The retained prefix
  and that range both lie in the original 25-byte script.

  Checked claims:
  * The checked subtraction recovers the exact fragment length.
  * The prospective output size selects the direct branch.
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

/-- The tag comparison for a direct count never reports above 28. -/
theorem directCount (limit : n ≤ 28) :
    (!(decide ((word n).toNat < (28 : Word).toNat) || word n == (28 : Word))) = false := by
  have size : (word n).toNat = n := by simp only [word, BitVec.toNat_ofNat]; omega
  simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toNat_inj, size, show (28 : Word).toNat = 28 from rfl]
  omega

/-- The checked loop measures the current input fragment before
adding its width to the current size and testing the inline limit. -/
theorem retainSize (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (src : r 3 = data) (size : r 6 = word h)
    (read : UserSpan p.readable (sp + 72) 8)
    (cursor : readLE m (sp + 72) 8 = data + word n)
    (room : h + n ≤ 25) :
    CheckedArrives p ⟨base + 149, r, f, m, fs⟩ (fun t =>
      t.pc = base + 176 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 3 = data ∧ t.regs 5 = word n ∧
      t.regs 10 = word n ∧ t.regs 12 = data + word n ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have sub : data + word n - data = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have sum : word n + word h = word (n + h) := (BitVec.ofNat_add _ _).symm
  x86_block code
  simp only [rsp, zeroAdd, cursor, src, sub, size, sum,
    (Spend.signatureWord (show n ≤ 784 by omega)).1,
    (Spend.signatureWord (show n + h ≤ 784 by omega)).1,
    show ((28 : Word).truncate 32).zeroExtend 64 = (28 : Word) from rfl,
    directCount (show n + h ≤ 28 by omega), Bool.false_eq_true, ↓reduceIte]
  exact ⟨read, (ex.2 176 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rsp, src, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
