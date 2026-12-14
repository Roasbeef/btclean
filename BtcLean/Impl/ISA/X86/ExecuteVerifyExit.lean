import BtcLean.Impl.ISA.X86.ExecuteVerifyCall

/-!
  # Both x86-64 verification success returns

  Checked claims:
  * A successful Boolean check returns a nil interface to the
    outer wrapper.
  * The wrapper consumes its saved dispatcher link and preserves
    both error words for either return.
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

/-- The positive branch pops its saved BP and the real +62 link
and returns nil without writing memory. -/
theorem verifyMatch {bp : Word}
    (mapped : Mapped btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify m)
    (ex : UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
    (read : UserSpan p.readable sp 80) (top : r 4 = sp) (nil : r 3 = 0) (yes : r 0 = 1)
    (saved : readLE m (sp + 64#64) 8 = bp)
    (link : readLE m (sp + 72#64) 8 = btcdAMD64OpcodeEqualVerifyBase + 62) :
    RunToRet (some p) ⟨btcdAMD64AbstractVerifyBase + 42, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualVerifyBase + 62 ∧ t.regs 4 = sp + 80 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 72#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The common wrapper return passes the received interface
unchanged to the dispatcher's +1541 continuation. -/
theorem leaveVerify {bp : Word}
    (mapped : Mapped btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify.size)
    (read : UserSpan p.readable sp 56) (top : r 4 = sp)
    (saved : readLE m (sp + 40#64) 8 = bp)
    (link : readLE m (sp + 48#64) 8 = btcdAMD64DispatchOpcodeBase + 1541) :
    RunToRet (some p) ⟨btcdAMD64OpcodeEqualVerifyBase + 62, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 1541 ∧ t.regs 4 = sp + 56 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64OpcodeEqualVerifyBase
        btcdAMD64OpcodeEqualVerify.size) := Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 48#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
