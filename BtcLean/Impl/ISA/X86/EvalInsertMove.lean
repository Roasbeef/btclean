import BtcLean.Impl.ISA.X86.EvalInsertRoom
import BtcLean.Impl.ISA.X86.Memmove

/-!
  # The end insertion requests a zero-length shift

  The linked prevector implementation always calls memmove before
  insertion. Subtracting the end offset from the measured size
  leaves no existing bytes to shift.

  Checked claims:
  * The stub receives adjacent inline addresses with zero length.
  * The new saved link names the instruction at +73.
-/

namespace BtcLean.Impl.ISA.X86.Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data atByte script guard : Word} {s t : State} {n : Nat}

/-- The count and offset are equal, so the checked call requests
zero bytes from the insertion point to the next inline byte. -/
theorem moveCall (code : Mapped coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert m)
    (ex : UserSpan p.executable coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert.size)
    (top : r 4 = sp) (link : UserSpan p.writable (sp - 8) 8)
    (dst : r 5 = script) (pos : r 3 = word n) (off : r 13 = word n)
    (len : r 2 = word n) :
    CheckedArrives p ⟨coreAMD64PrevectorInsertBase + 56, r, f, m, fs⟩ (fun t =>
      t.pc = SpendImages.coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64PrevectorInsertBase + 73) ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = script ∧ t.regs 13 = script + word n ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 7 = script + word n + 1 ∧ t.regs 6 = script + word n ∧ t.regs 2 = 0) := by
  x86_block code
  simp only [top, pos, len, off, dst, zeroAdd, BitVec.sub_self, BitVec.add_comm (word n) script]
  rw [← BitVec.add_assoc (word n) script 1, BitVec.add_comm (word n) script,
    BitVec.add_assoc script (word n) 1]
  exact ⟨link, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, dst, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.InlineInsert
