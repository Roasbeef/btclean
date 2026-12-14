import BtcLean.Impl.ISA.X86.ExecuteDupOne
import BtcLean.Impl.ISA.X86.ExecuteNopDispatch

/-!
  # The linked x86-64 OP_DUP handler

  The opcode record selects table entry 118. That branch passes the
  embedded main stack and the constant one to DupN.

  Checked claims:
  * The linked branch calls DupN with the exact saved return address.
  * The dispatcher restores the saved frame and forwards both error words.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a


/-- The linked absolute table entry for OP_DUP selects the call to DupN. -/
theorem dupTarget : Opcode.target 118 = btcdAMD64DispatchOpcodeBase + 1246 := by decide +kernel

/-- The OP_DUP branch calls DupN(1) on the engine's main stack,
pushing its continuation at the top of the helper frame. -/
theorem callDup (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable sp 148) (read : UserSpan p.readable vm 440)
    (top : r 4 = sp + 136) (recv : r 0 = vm) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 1246, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DupNBase ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 1 ∧
      t.mem = storeLE 8 m (sp + 128) (btcdAMD64DispatchOpcodeBase + 1264)) := by
  x86_block mapped
  simp only [top, recv, zeroAdd, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- After DupN returns, the dispatcher restores its parent and forwards
the helper's error interface to executeOpcode. -/
theorem leaveDupDispatch (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64))
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    RunToRet (some p) ⟨btcdAMD64DispatchOpcodeBase + 1264, r, f, m, fs⟩ (fun t =>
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
