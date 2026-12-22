import BtcLean.Impl.ISA.X86.EvalSignatureCount

/-!
  # The checked empty signature branch in the Core x86 builder

  Empty vectors have coincident begin and end pointers. The builder
  updates the length field by zero and skips its payload loop.

  Checked claims:
  * The linked comparison takes the exit to +194 without any payload access.
  * The four-byte count store contains only the original header width.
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

/-- The count update and equal-pointer test reach the epilogue without
reading either endpoint of the empty range. -/
theorem countEmpty (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (dst : r 3 = script) (src : r 12 = data)
    (len : r 14 = 0) (hi : r 15 = data)
    (size : readLE m (script + 28) 4 = word h)
    (read : UserSpan p.readable (script + 28) 4)
    (write : UserSpan p.writable (script + 28) 4) :
    CheckedArrives p ⟨base + 150, r, f, m, fs⟩ (fun t =>
      t.pc = base + 194 ∧ t.fsBase = fs ∧
      t.mem = storeLE 4 m (script + 28) (word h) ∧
      t.regs 4 = r 4 ∧ t.regs 3 = script) := by
  x86_block code
  simp only [dst, len, hi, zeroAdd, addZero, size]
  refine ⟨⟨read, write⟩, ?_⟩
  have saved := code.afterStore 4 (word h) (Payload.textAway write ex)
  x86_block saved
  rw [src, hi, ite_eq_left (show (data == data) = true by simp)]
  exact ⟨(ex.2 194 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, dst⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
