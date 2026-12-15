import BtcLean.Impl.ISA.X86.ExecuteFindReturn

/-!
  # The btcd x86-64 removal caller's linked return

  Checked claims:
  * SETNE compares the returned length to the saved script length.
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

variable {idx n : Nat} {flag : Word}

variable {cut len : Nat}

/-- The original script length determines the flag in DIL. The
caller delivers both that flag and the same slice to the base verifier. -/
theorem removalReturn (mapped : Mapped btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature m)
    (ex : UserSpan p.executable btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature.size)
    (read : UserSpan p.readable sp 88) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 64#64) 8 = btcdAMD64BaseSigVerifierVerifyBase + 69)
    (size : readLE m (sp + 80#64) 8 = 25) :
    RunToRet (some p) ⟨btcdAMD64RemoveSignatureBase + 77, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 69 ∧ t.regs 4 = sp + 72 ∧
      t.regs 5 = readLE m (sp + 56) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      (t.regs 7).truncate 8 = if r 3 = 25 then 0 else 1) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64RemoveSignatureBase
        btcdAMD64RemoveSignature.size) := Need.some.mpr ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, size]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), by rw [ret]; decide, ret, ?_⟩
  simp
  split <;> simp_all

end BtcLean.Impl.ISA.X86.Execute
