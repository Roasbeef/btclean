import BtcLean.Impl.ISA.X86.EvalDeletionRange

/-!
  # Rejoining at the pattern length check

  The empty fragment skips a redundant store. The nonempty
  loop reloads the exact count and writes it back to the spill.
  Since those words agree, both paths preserve the same memory.

  Checked claims:
  * Writing back a four-byte read changes no memory.
  * Both paths reach +265 with the copied fragment intact.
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

private theorem restoreSpill (m : Memory) (a : Word) : storeLE 4 m a (readLE m a 4) = m := by
  funext x
  by_cases small : (x - a).toNat < 4
  · simp only [storeLE, ite_eq_left small]
    have addr : m x = m (a + BitVec.ofNat 64 (x - a).toNat) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    apply Eq.trans _ addr.symm
    generalize (x - a).toNat = k at small ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases k <;> interval_cases j <;> simp [readLE]
  · simp only [storeLE, ite_eq_right small]

/-- A nonempty fragment refreshes the size spill before checking the
pattern. The write leaves memory exactly as on the empty shortcut. -/
theorem retainRefresh (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (count : readLE m (sp + 108) 4 = word h)
    (spill : readLE m (sp + 8) 4 = word h) (limit : h ≤ 25)
    (read : UserSpan p.readable (sp + 108) 4) (write : UserSpan p.writable (sp + 8) 4) :
    CheckedArrives p ⟨base + (if n = 0 then 265 else 257), r, f, m, fs⟩ (fun t =>
      t.pc = base + 265 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  by_cases empty : n = 0
  · rw [ite_eq_left empty]
    exact ⟨(ex.2 265 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rsp, rfl, rfl, rfl⟩
  rw [ite_eq_right empty]
  x86_block code
  simp only [rsp, zeroAdd, count, (Spend.signatureWord (show h ≤ 784 by omega)).1]
  refine ⟨read, write, (ex.2 265 (by decide +kernel)).1, _, .refl,
    rfl, rfl, ?_, rsp, rfl, rfl, rfl⟩
  rw [← spill]
  exact restoreSpill m _

end BtcLean.Impl.ISA.X86.Eval.Deletion
