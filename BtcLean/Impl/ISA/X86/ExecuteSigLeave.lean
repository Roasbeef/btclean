import BtcLean.Impl.ISA.X86.ExecuteSigStore
import BtcLean.Impl.ISA.X86.ExecuteEqualLeave

/-!
  # The checked x86-64 CHECKSIG return

  Checked claims:
  * The opcode restores its saved frame pointer and returns a nil interface.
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

variable {s t u v : State}

/-- The checked epilogue restores RBP and returns nil at the dispatcher's +2543 link. -/
theorem leaveCheckSig {bp : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable sp 1064) (top : r 4 = sp)
    (saved : readLE m (sp + 1048#64) 8 = bp)
    (link : readLE m (sp + 1056#64) 8 = btcdAMD64DispatchOpcodeBase + 2543) :
    RunToRet (some p) ⟨btcdAMD64OpcodeCheckSigBase + 2705, r, f, m, fs⟩ (fun t =>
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
