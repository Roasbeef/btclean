import BtcLean.Impl.ISA.X86.EvalEqualPopEnd

/-!
  # Releasing the x86-64 popstack helper's nonempty payload

  The one-byte result takes the nonnull branch. The helper checks its
  saved canary and restores both registers before jumping to sized delete.

  Checked claims:
  * `popDelete` subtracts the actual allocation pointers to pass size one.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

/-- The helper takes the nonnull branch, checks the frame guard and
tail-calls sized delete on the one-byte buffer with the saved RBX and RBP. -/
theorem popDelete {low ptr bp : Word}
    (code : Mapped coreAMD64PopStackBase coreAMD64PopStack m)
    (ex : UserSpan p.executable coreAMD64PopStackBase coreAMD64PopStack.size)
    (top : r 4 = low) (old : r 0 = array + 72)
    (first : readLE m (array + 48#64) 8 = ptr)
    (limit : readLE m (array + 64#64) 8 = ptr + 1) (nonnull : ptr ≠ 0)
    (saved : readLE m (low + 8) 8 = readLE m (fs + 40) 8)
    (rbx : readLE m (low + 24) 8 = stack) (rbp : readLE m (low + 32#64) 8 = bp)
    (slots : UserSpan p.readable array 96)
    (load : UserSpan p.readable low 40) (guard : UserSpan p.readable (fs + 40) 8) :
    CheckedArrives p ⟨coreAMD64PopStackBase + 41, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64SizedDeleteBase ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = low + 40 ∧ t.regs 3 = stack ∧ t.regs 5 = bp ∧ t.regs 12 = r 12 ∧
      t.regs 7 = ptr ∧ t.regs 6 = 1 := by
  x86_block code
  simp only [old, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, first]
  refine ⟨slots.field 48 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using nonnull)]
  x86_block code
  simp only [top, zeroAdd, saved]
  refine ⟨load.field 8 8 (by decide), guard, ?_⟩
  rw [ite_eq_right (by simp)]
  x86_block code
  simp only [top, old, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    limit, rbx, rbp]
  rw [BitVec.add_comm ptr (1 : Word), BitVec.add_sub_cancel]
  exact ⟨slots.field 64 8 (by decide), load.field 24 8 (by decide),
    load.field 32 8 (by decide), show coreAMD64SizedDeleteBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
