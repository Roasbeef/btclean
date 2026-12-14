import BtcLean.Impl.ISA.X86.ExecuteEqualFrame
import BtcLean.Impl.ISA.X86.ExecuteNip

/-!
  # The x86-64 call from opcodeEqualVerify to opcodeEqual

  Checked claims:
  * The linked stack guard and saved fields lead to the real
    opcodeEqual entry with the caller's engine.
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

/-- The outer frame holds the caller BP, slice pointer, opcode
record and engine. The final store is the call's return link. -/
def verifySaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 456) (r 5))
    (sp + 480) (r 3)) (sp + 472) (r 0)) (sp + 504) (r 6))
    (sp + 408) (btcdAMD64OpcodeEqualVerifyBase + 37)

/-- The checked wrapper reaches opcodeEqual with the engine in RSI
and the opcodeEqualVerify continuation at +37. -/
theorem enterEqual
    (mapped : Mapped btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify.size)
    (safe : DisjointRead sp 512 btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify.size)
    (write : UserSpan p.writable sp 512)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 464).toNat)
    (top : r 4 = sp + 464) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualVerifyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualBase ∧ t.regs 4 = sp + 408 ∧ t.regs 5 = sp + 456 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 6 = r 6 ∧ t.mem = verifySaved m sp r) := by
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map456 := mapped.afterStore 8 (r 5) (safe.storeField 456 8 (by decide))
  x86_block map456
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map480 := map456.afterStore 8 (r 3) (safe.storeField 480 8 (by decide))
  x86_block map480
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map472 := map480.afterStore 8 (r 0) (safe.storeField 472 8 (by decide))
  x86_block map472
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map504 := map472.afterStore 8 (r 6) (safe.storeField 504 8 (by decide))
  x86_block map504
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The inner frame saves the incoming BP and engine, the address
of the stack receiver and its first nipN link. -/
def equalSaved (m : Memory) (sp vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 400) (sp + 456))
    (sp + 448) vm) (sp + 392) (vm + 288)) (sp + 288) (btcdAMD64OpcodeEqualBase + 47)

/-- opcodeEqual requests the last slice, with index zero and a
link to the error check after the first call. -/
theorem equalFirst
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (safe : DisjointRead sp 512 btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (write : UserSpan p.writable sp 512) (read : UserSpan p.readable vm 440)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 408).toNat)
    (top : r 4 = sp + 408) (base : r 5 = sp + 456) (recv : r 6 = vm) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 0 ∧ t.mem = equalSaved m sp vm) := by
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
  have map448 := map400.afterStore 8 (r 6) (safe.storeField 448 8 (by decide))
  x86_block map448
  simp only [recv, zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [recv] at map448
  have map392 := map448.afterStore 8 (vm + 288) (safe.storeField 392 8 (by decide))
  x86_block map392
  simp only [base, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
