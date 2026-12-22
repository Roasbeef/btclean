import BtcLean.Impl.ISA.X86.ExecuteSigLeave

/-!
  # x86-64 positive errors.As branch in CHECKSIG

  The linked handler reloads its own saved interface when the class
  test succeeds. The pointer returned to the dispatcher is the source
  box, even though errors.As also assigns a copy to its target.

  Checked claims:
  * The positive class test selects the early non-nil return.
  * The handler restores its caller and returns both original spills.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sp bp : Word}

/-- Returning one from errors.As takes the checked early RET with
both interface words read back from the CHECKSIG handler's own frame. -/
theorem leaveDerError (code : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable sp 1064) (top : r 4 = sp) (yes : r 0 = 1)
    (saved : readLE m (sp + 1048#64) 8 = bp)
    (link : readLE m (sp + 1056#64) 8 = btcdAMD64DispatchOpcodeBase + 2543) :
    RunToRet (some p) ⟨btcdAMD64OpcodeCheckSigBase + 2277, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 2543 ∧ t.regs 4 = sp + 1064 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = readLE m (sp + 376) 8 ∧ t.regs 3 = readLE m (sp + 720) 8) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size) :=
    Need.some.mpr ex
  x86_block code
  rw [yes, ite_eq_left (by decide)]
  x86_block code
  have zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
  simp only [top, BitVec.reduceAdd, zeroAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [link]; decide, link, rfl, saved, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
