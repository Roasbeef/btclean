import BtcLean.Impl.ISA.X86.EvalSignatureLength

/-!
  # Core measures the signature payload and checks direct room

  The length includes the actual marker and any length bytes at the
  destination. Both calls start from the same input vector bounds.

  Checked claims:
  * The active header selects the direct representation.
  * The full size determines whether the builder must grow the destination.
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
  {base sp fs data array atByte script guard : Word} {s t : State} {n : Nat}

/-- The linked bounds check compares the sum of the direct header
size and the source length with the 28 inline bytes. -/
theorem payloadSpace {h : Nat}
    (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (dst : r 3 = script) (obj : r 5 = array)
    (slot : UserSpan p.readable array 16)
    (start : readLE m array 8 = data) (stop : readLE m (array + 8) 8 = data + word n)
    (size : readLE m (script + 28) 4 = word h) (read : UserSpan p.readable (script + 28) 4)
    (short : h ≤ 3) (bound : n ≤ 520) :
    CheckedArrives p ⟨base + 90, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if h + n ≤ 28 then 133 else 480) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ t.regs 3 = script ∧ t.regs 5 = word h ∧
      t.regs 12 = data ∧ t.regs 13 = word h ∧ t.regs 14 = word n ∧
      t.regs 15 = data + word n ∧ t.regs 0 = word (h + n) ∧ t.regs 2 = 0) := by
  have len : data + word n - data = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have zx := Count.zeroWord (n := h) (by omega)
  x86_block code
  simp only [dst, obj, zeroAdd, addZero, start, stop, len, size]
  refine ⟨Spend.xSlot slot (by decide), ?_, read, ?_⟩
  · simpa using slot.field 0 8 (by decide)
  rw [Barrier.above, ite_eq_right (by simp [word]; omega)]
  x86_block code
  have sum : word h + word n = word (h + n) := by rw [word, word, word, BitVec.ofNat_add]
  have total := Count.zeroWord (n := h + n) (by omega)
  simp only [zeroAdd, addZero, zx, sum, total]
  rw [Barrier.above]
  by_cases direct : h + n ≤ 28
  · rw [ite_eq_right (by simp [word]; omega)]
    exact ⟨(ex.2 133 (by decide +kernel)).1, _, .refl, by simp [direct], rfl, rfl,
      rfl, dst, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (by simp [word]; omega)]
  exact ⟨(ex.2 480 (by decide +kernel)).1, _, .refl, by simp [direct], rfl, rfl,
    rfl, dst, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
