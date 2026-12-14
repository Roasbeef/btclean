import BtcLean.Impl.ISA.X86.ExecuteVerifyMismatch

/-!
  # Boxing the x86-64 verification failure

  Checked claims:
  * The caller reloads error code 21 and stores the code, message
    pointer and length in its local 24-byte Go error.
  * The checked CALL reaches runtime.convT at the +133 link.
    Its continuation returns the converted pointer with the pinned table.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The three local words are followed by the conversion call's
return address below the helper's active stack. -/
def verifyError (m : Memory) (sp ptr len : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 48) 21)
    (sp + 56) ptr) (sp + 64) len) sp (btcdAMD64AbstractVerifyBase + 133)

/-- The checked continuation uses the string result, the saved
error number and the pinned type pointer to request conversion. -/
theorem verifyBox
    (mapped : Mapped btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify m)
    (ex : UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (safe : DisjointRead sp 72 btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (write : UserSpan p.writable sp 72)
    (read : UserSpan p.readable (sp + 104) 8)
    (saved : readLE m (sp + 104) 8 = 21) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64AbstractVerifyBase + 93, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ConvTBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = errorType btcdAMD64ErrorITab ∧ t.regs 3 = sp + 48 ∧
      t.mem = verifyError m sp (r 0) (r 3)) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  erw [saved]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have err := mapped.afterStore 8 21 (safe.storeField 48 8 (by decide))
  x86_block err
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have name := err.afterStore 8 (r 0) (safe.storeField 56 8 (by decide))
  x86_block name
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have size := name.afterStore 8 (r 3) (safe.storeField 64 8 (by decide))
  x86_block size
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨?_, ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · simpa using write.field 0 8 (by decide)
  · dsimp only
    decide
  rfl

/-- With the actual converted pointer in RAX the linked epilogue
loads the error table and returns this interface to the wrapper. -/
theorem verifyReject {bp : Word}
    (mapped : Mapped btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify m)
    (ex : UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (read : UserSpan p.readable sp 80) (top : r 4 = sp)
    (saved : readLE m (sp + 64#64) 8 = bp)
    (link : readLE m (sp + 72#64) 8 = btcdAMD64OpcodeEqualVerifyBase + 62) :
    RunToRet (some p) ⟨btcdAMD64AbstractVerifyBase + 133, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualVerifyBase + 62 ∧ t.regs 4 = sp + 80 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 72#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
