import BtcLean.Impl.ISA.X86.ExecuteHashStore

/-!
  # The x86-64 OP_HASH160 success epilogues

  Checked claims:
  * The opcode handler returns nil at the saved dispatch link.
  * The dispatcher's own return takes the same nil result to
    executeOpcode, with both stack frames restored.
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

/-- The checked opcode handler returns nil and pops both saved words. -/
theorem leaveHashOpcode {bp : Word}
    (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (read : UserSpan p.readable sp 112) (top : r 4 = sp)
    (saved : readLE m (sp + 96#64) 8 = bp)
    (link : readLE m (sp + 104#64) 8 = btcdAMD64DispatchOpcodeBase + 2437) :
    RunToRet (some p) ⟨btcdAMD64OpcodeHash160Base + 312, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 2437 ∧ t.regs 4 = sp + 112 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 104#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The dispatcher's HASH160 branch returns with the same result registers. -/
theorem leaveHashDispatch (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64))
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    RunToRet (some p) ⟨btcdAMD64DispatchOpcodeBase + 2437, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
