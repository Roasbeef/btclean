import BtcLean.Impl.ISA.X86.EvalSignatureRequest

/-!
  # The short relocation arm of change_capacity

  The stored direct count ranges from one to three bytes. After
  checking the allocator's RAX, the helper skips its eight-byte,
  four-byte and empty cases in turn.

  Checked claims:
  * A nonzero result and the short count reach the first byte load.
  * The object, length, capacity, higher saved registers and memory survive.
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

/-- The successful allocation and the saved header length choose
the nonempty short-copy path with all saved operands intact. -/
theorem resizeSmall
    (code : Mapped base coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (fresh : r 0 ≠ 0) (old : r 12 = word h) (pos : 0 < h) (small : h ≤ 3) :
    CheckedArrives p ⟨base + 128, r, f, m, fs⟩ (fun t =>
      t.pc = base + 158 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have few : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  x86_block code
  rw [ite_eq_right (by simpa using fresh)]
  x86_block code
  rw [old, ite_eq_right (by rcases few with rfl | rfl | rfl <;> decide)]
  x86_block code
  rw [old, ite_eq_right (by rcases few with rfl | rfl | rfl <;> decide)]
  x86_block code
  rw [old, ite_eq_right (by rcases few with rfl | rfl | rfl <;> decide)]
  exact ⟨(ex.2 158 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
