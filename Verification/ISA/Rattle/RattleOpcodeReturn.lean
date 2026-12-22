import RattleReturnBlock
import RattleEncodingEntry
import BtcLean.Impl.ISA.X86.EngineWitnessEmptyTerminal

/-!
  # The two returns from the opcode dispatcher to Step

  Checked claims:
  * The dispatcher restores executeOpcode and forwards both Go error words.
  * The next three cycles restore Step without changing the error or RAM.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs sp : Word}

/-- The dispatcher's CHECKSIG branch returns with the same result registers. -/
theorem leave_sig_dispatch (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (aligned : sp.toNat % 8 = 0)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64))
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    ReturnSegment p ⟨btcdAMD64DispatchOpcodeBase + 2543, r, f, m, fs⟩ (fun k t => k = 3 ∧
      t.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  rattle_return mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot read (by decide), frame_slot aligned (by decide), by decide,
    trivial, rfl, trivial⟩

/-- The opcode method forwards both error words to Step, restoring
its saved base pointer and the stack pointer at the call. -/
theorem leave_opcode (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (aligned : sp.toNat % 8 = 0)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 48)
    (bp : readLE m (sp + 112#64) 8 = sp + 368)
    (link : readLE m (sp + 120#64) 8 = btcdAMD64EngineStepBase + 331) :
    ReturnSegment p ⟨btcdAMD64ExecuteOpcodeBase + 624, r, f, m, fs⟩ (fun k t => k = 3 ∧
      t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  rattle_return mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot read (by decide), frame_slot aligned (by decide), by decide,
    trivial, rfl, trivial⟩

#assert_axioms leave_sig_dispatch
#assert_axioms leave_opcode

end BtcLean.Impl.ISA.X86.Rattle
