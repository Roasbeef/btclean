import BtcLean.Impl.ISA.X86.ExecuteEqualExit

/-!
  # The x86-64 call to abstractVerify

  Checked claims:
  * A nil error from opcodeEqual leads the wrapper to request
    verification of its result with error code 21.
  * The helper saves its opcode record and status, then calls
    PopBool on the original engine's main stack.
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

/-- The wrapper reloads the opcode and receiver and supplies
error code 21 to abstractVerify. -/
theorem callVerify
    (mapped : Mapped btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify.size)
    (read : UserSpan p.readable sp 512) (write : UserSpan p.writable sp 512)
    (top : r 4 = sp + 416) (nil : r 0 = 0)
    (op : readLE m (sp + 472) 8 = ptr) (arg : readLE m (sp + 504) 8 = vm) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualVerifyBase + 37, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64AbstractVerifyBase ∧ t.regs 4 = sp + 408 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = ptr ∧ t.regs 3 = vm ∧ t.regs 1 = 21 ∧
      t.mem = storeLE 8 m (sp + 408) (btcdAMD64OpcodeEqualVerifyBase + 62)) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, op, arg,
    rfl, rfl⟩
  dsimp only
  decide

/-- The helper frame stores the wrapper BP, the opcode pointer,
the error code and the PopBool return address. -/
def verifyStores (m : Memory) (sp ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 400) (sp + 456))
    (sp + 416) ptr) (sp + 432) 21) (sp + 328) (btcdAMD64AbstractVerifyBase + 42)

/-- The linked guard and stack address check permit the call to
PopBool on the original main stack. -/
theorem verifyPop
    (mapped : Mapped btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify m)
    (ex : UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (safe : DisjointRead sp 512 btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (write : UserSpan p.writable sp 512) (read : UserSpan p.readable vm 440)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 408).toNat)
    (top : r 4 = sp + 408) (base : r 5 = sp + 456)
    (op : r 0 = ptr) (recv : r 3 = vm) (code : r 1 = 21) :
    CheckedArrives p ⟨btcdAMD64AbstractVerifyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PopBoolBase ∧ t.regs 4 = sp + 328 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.mem = verifyStores m sp ptr) := by
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map400 := mapped.afterStore 8 (r 5) (safe.storeField 400 8 (by decide))
  x86_block map400
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map416 := map400.afterStore 8 (r 0) (safe.storeField 416 8 (by decide))
  x86_block map416
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map432 := map416.afterStore 8 (r 1) (safe.storeField 432 8 (by decide))
  x86_block map432
  simp only [recv, base, op, code, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
