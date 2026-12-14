import BtcLean.Impl.ISA.X86.ExecutePushJump
import BtcLean.Impl.ISA.X86.ExecuteZeroPush

/-!
  # The in-place x86-64 payload append path

  All 78 data-push opcodes share one handler. The comparison uses the
  incremented depth and the stack capacity. When the depth is below
  capacity, the register arguments survive and growslice is skipped.

  Checked claims:
  * The in-place branch keeps the existing array and all payload words.
  * The handler returns nil through the checked dispatcher RET.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ptr len capacity : Word} {d slots : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- A stack with at least one free item uses its existing array,
leaving all three words of the payload slice in registers. -/
theorem skipSliceGrowth
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable vm 440)
    (engine : r 0 = vm) (stack : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (bound : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 236, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 370 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 8 = main ∧ t.regs 0 = vm ∧ t.regs 3 = word (d + 1) ∧
      t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using stack.1
  have len : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using stack.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using stack.2.2
  have plus : word d + 1 = word (d + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  have fits : ¬(word slots).toNat < (word (d + 1)).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block mapped
  simp only [zeroAdd, engine, data, len, cap, plus]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; exact fits)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, engine, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The dispatcher restores the saved frame pointer and returns both
nil error words to the checked continuation in executeOpcode. -/
theorem leaveSlice (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64))
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    RunToRet (some p) ⟨btcdAMD64DispatchOpcodeBase + 422, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
