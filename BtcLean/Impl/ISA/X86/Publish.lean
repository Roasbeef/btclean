import BtcLean.Impl.ISA.X86.Box

/-!
  # Returning a malformed-push error on x86-64

  Checked claims:
  * From all three runtime.convT returns, the linked code installs the
    error and returns false with the caller frame intact when the Go
    write barrier is disabled.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- After runtime.convT, the disabled-barrier path installs the returned
object, makes the error interface non-nil and returns false to the caller. -/
theorem returns_error (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (why : PushFailure) (tok ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead tok 88 (sp - 8) 8) (ret : DisjointRead tok 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) (receiver : readLE m (frame sp + 120) 8 = tok)
    (flag : DisjointRead tok 88 btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0) :
    Finishes ⟨afterBox why, r, f, m, fs⟩ (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = setError m tok btcdAMD64ErrorITabBase (r 0) ∧
      HasError t.mem tok btcdAMD64ErrorITabBase (r 0)) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdAMD64ErrorITabBase)
    text (by decide) mapped
  have last := mapped_store (off := 80) (n := 8) (v := r 0) text (by decide) first
  have read : DisjointRead (tok + 72) 8 btcdAMD64Barrier 4 := flag.storeField 72 8 (by decide)
  have keep := setError_framed m tok btcdAMD64ErrorITabBase (r 0)
  cases why <;> dsimp only [afterBox] <;> x86_block mapped <;>
    simp only [zeroAdd, stack, receiver] <;> x86_block first <;>
    erw [read.read_store, disabled, ite_eq_left (by decide)] <;> x86_block first <;>
    simp only [zeroAdd] <;> x86_block last <;>
    simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel] <;>
    exact ⟨(keep _ _ ret).trans caller, trivial, (keep _ _ slot).trans saved,
      rfl, has_error m tok btcdAMD64ErrorITabBase (r 0) (by decide)⟩

end BtcLean.Impl.ISA.X86.Next
