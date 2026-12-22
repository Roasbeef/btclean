import BtcLean.Impl.ISA.X86.ExecuteEmptySignature
import BtcLean.Impl.ISA.X86.ExecuteSigLeave

/-!
  # The x86-64 nil-test and return for an empty signature

  The empty-signature arm has a separate capacity check and epilogue.
  It returns nil after pushing the empty Boolean slice.

  Checked claims:
  * A nil key-encoding result selects the first slot on an empty stack.
  * The handler returns through the saved dispatcher link.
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

/-- A nil return reloads the engine and checks the available stack slot.
The array, incremented length and engine reach the branch's own stores. -/
theorem emptyRoom
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp) (nil : r 0 = 0)
    (link : UserSpan p.readable (sp + 1096) 8)
    (saved : readLE m (sp + 1096) 8 = vm)
    (read : UserSpan p.readable vm 440)
    (head : SliceAt m (vm + 288) main 0 1003) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2775, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2903 ∧ t.regs 4 = sp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = vm ∧ t.regs 0 = main ∧ t.regs 3 = 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = 0 := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using head.2.2
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, saved, data, depth, cap]
  refine ⟨link, Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The empty-signature epilogue returns nil through the saved dispatcher link. -/
theorem leaveEmptyCheckSig {bp : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable sp 1064) (top : r 4 = sp)
    (saved : readLE m (sp + 1048#64) 8 = bp)
    (link : readLE m (sp + 1056#64) 8 = btcdAMD64DispatchOpcodeBase + 2543) :
    RunToRet (some p) ⟨btcdAMD64OpcodeCheckSigBase + 2963, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 2543 ∧ t.regs 4 = sp + 1064 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 1056#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
