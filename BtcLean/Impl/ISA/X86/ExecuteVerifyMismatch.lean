import BtcLean.Impl.ISA.X86.ExecuteVerifyExit

/-!
  # Calling the x86-64 string helper on mismatch

  Checked claims:
  * The nil error and false bit select the actual failure branch.
  * The linked helper receives the opcode name and failure suffix
    with the +93 continuation saved by CALL.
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

/-- The verification helper reads the saved opcode record,
loads its name and calls concatstring2 with the linked suffix. -/
theorem verifyMismatch {op : Word}
    (mapped : Mapped btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify m)
    (ex : UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (top : r 4 = sp + 336) (nil : r 3 = 0) (no : r 0 = 0)
    (read : UserSpan p.readable sp 512) (write : UserSpan p.writable sp 512)
    (got : readLE m (sp + 416) 8 = op)
    (name : readLE m (op + 8) 8 = ptr) (width : readLE m (op + 16) 8 = len)
    (first : UserSpan p.readable (op + 8) 8) (second : UserSpan p.readable (op + 16) 8) :
    CheckedArrives p ⟨btcdAMD64AbstractVerifyBase + 42, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ConcatString2Base ∧ t.regs 4 = sp + 328 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0 ∧ t.regs 3 = ptr ∧ t.regs 1 = len ∧
      t.regs 7 = btcdAMD64VerifyFailedBase ∧ t.regs 6 = 7 ∧
      t.mem = storeLE 8 m (sp + 328) (btcdAMD64AbstractVerifyBase + 93)) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  erw [got]
  refine ⟨Spend.xSlot read (by decide), first, second, Spend.xSlot write (by decide), ?_, _,
    .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, name, width, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
