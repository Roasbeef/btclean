import BtcLean.Impl.ISA.X86.ExecuteHandler

/-!
  # Dispatching an x86-64 positive constant

  The sixteen opcodes share one linked address. The handler
  subtracts 80 from the byte loaded by the dispatcher, extracts
  the low byte and calls PushInt on the main stack.

  Checked claims:
  * OP_1 through OP_16 supply their corresponding positive integer.
  * The saved link returns to dispatchOpcode at offset 485.
  * The dispatch epilogue returns a nil error to executeOpcode.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs vm : Word} {f : Flags}
  {op : UInt8} {n : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Each positive constant uses the same target in the linked table. -/
theorem positiveTarget (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n) :
    Opcode.target op.toNat = btcdAMD64DispatchOpcodeBase + 463 := by
  have eq : op.toNat = 81 + (n - 1) := by omega
  rw [eq]
  exact Opcode.constant_targets.2 ⟨n - 1, by omega⟩

/-- The linked positive handler calls PushInt with the main stack
and the integer encoded by the opcode byte in DX. -/
theorem selectPositive (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable sp 192)
    (top : r 4 = sp + 128) (ptr : r 0 = vm) (byte : r 2 = op.toBitVec.zeroExtend 64)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 463, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushIntBase ∧ t.regs 4 = sp + 120 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = BitVec.ofNat 64 n ∧
      t.mem = storeLE 8 m (sp + 120) (btcdAMD64DispatchOpcodeBase + 485)) := by
  x86_block mapped
  simp only [zeroAdd, ptr, top, byte, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · dsimp only
    decide
  dsimp only
  simp only [put_apply, show (3 : Nat) ≠ 4 by decide, ite_false, ite_true, eq_self]
  have bits : op.toBitVec = BitVec.ofNat 8 (80 + n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact opcode
  rw [bits]
  have cases : ∀ i : Fin 17,
      (((BitVec.ofNat 8 (80 + i.val)).zeroExtend 64 + (-80)).truncate 32 |>.zeroExtend 64
        |>.truncate 8 |>.zeroExtend 64) = BitVec.ofNat 64 i.val := by decide
  exact cases ⟨n, by omega⟩

/-- After PushInt returns, the dispatcher restores its caller and
returns a nil error. -/
theorem leavePositive (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64))
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    RunToRet (some p) ⟨btcdAMD64DispatchOpcodeBase + 485, r, f, m, fs⟩ (fun t =>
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
