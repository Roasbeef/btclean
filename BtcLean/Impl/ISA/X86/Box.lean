import BtcLean.Impl.ISA.X86.Concat
import BtcLean.Impl.ISA.ErrorValue

/-!
  # x86-64 conversion of a malformed-push error to an interface

  After concatenation, the caller constructs the local value. Its type
  must agree with the pointer in the linked interface table.

  Checked claims:
  * All three continuations reach runtime.convT through CALL
    with the error type, value, return address and caller context.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The return PC after the runtime copies the error. -/
def afterBox : PushFailure → Word
  | .direct => btcdAMD64NextBase + 429
  | .header => btcdAMD64NextBase + 1146
  | .payload => btcdAMD64NextBase + 783

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The link pushed for convT leaves the three-word error value intact. -/
theorem saved_fields (m : Memory) (sp ptr len ra : Word) :
    ErrorValueAt (store64 (errorValue m sp ptr len) (sp - 8) ra) (sp + 80) ptr len := by
  have slots : DisjointRead (sp - 8) 8 (sp + 80) 24 := by
    rw [BitVec.sub_eq_add_neg]
    apply DisjointRead.atOffsets
    decide
  have hd : DisjointRead (sp - 8) 8 (sp + 80) 8 :=
    fun j hj => slots j (by omega)
  have fst : DisjointRead (sp - 8) 8 (sp + 80 + 8) 8 := slots.field 8 8 (by decide)
  have snd : DisjointRead (sp - 8) 8 (sp + 80 + 16) 8 := slots.field 16 8 (by decide)
  unfold ErrorValueAt store64
  rw [hd.read_store, fst.read_store, snd.read_store]
  exact error_fields ..

/-- Every continuation after concatstring4 passes the type from the linked
itab and a pointer to code 27 and the two returned words to runtime.convT.
The CALL pushes the matching return address outside that value. -/
theorem enter_box (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (why : PushFailure)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 4) 104 btcdAMD64NextBase btcdAMD64Next.size) :
    Arrives ⟨afterConcat why, r, f, m, fs⟩ (fun t => t.pc = btcdAMD64ConvTBase ∧
      t.mem = store64 (errorValue m (r 4) (r 0) (r 3)) (r 4 - 8) (afterBox why) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = errorType btcdAMD64ErrorITab ∧ t.regs 3 = r 4 + 80 ∧
      ErrorValueAt t.mem (t.regs 3) (r 0) (r 3)) := by
  have code := mapped_store (off := 80) (n := 8) (v := 27) text (by decide) mapped
  have ptr := mapped_store (off := 88) (n := 8) (v := r 0) text (by decide) code
  have len := mapped_store (off := 96) (n := 8) (v := r 3) text (by decide) ptr
  cases why <;> dsimp only [afterConcat] <;> x86_block mapped <;> simp only [zeroAdd] <;>
    x86_block code <;> simp only [zeroAdd] <;> x86_block ptr <;> simp only [zeroAdd] <;>
    x86_block len <;> simp only [zeroAdd] <;>
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, saved_fields ..⟩

end BtcLean.Impl.ISA.X86.Next
