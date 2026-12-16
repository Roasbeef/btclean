import BtcLean.Impl.ISA.X86.ExecuteWireDigestSigner

/-!
  # The actual x86-64 digest return sites

  Checked claims:
  * The driver returns to the signing function at +668.
  * The signer loads the saved result pointer and returns a 32-byte slice at +101.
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

/-- The two stack words after the temporary restore the signing caller. -/
theorem wireDriverExit
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (read : UserSpan p.readable sp 120) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 112) 8 = btcdAMD64CalcSignatureHashBase + 668) :
    RunToRet (some p)
      ⟨btcdAMD64DoubleHashRawBase + 236, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 668 ∧ t.regs 4 = sp + 120 ∧
      t.regs 5 = readLE m (sp + 104) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DoubleHashRawBase
        btcdAMD64DoubleHashRaw.size) := Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by change (readLE m (sp + 112) 8).toNat < 2 ^ 47; rw [ret]; decide, ret, by repeat' constructor⟩

/-- The signing caller selects the stack digest as source and its
earlier saved allocation as destination. -/
theorem wireSignerStart
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable (sp + 232) 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 668, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 679 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 1 = sp + 8 ∧
      t.regs 0 = readLE m (sp + 232) 8 ∧ t.mem = m) := by
  x86_block mapped 679
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨read, (ex.2 679 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The signing function returns its real result pointer with length
and capacity 32, restoring the earlier verifier frame. -/
theorem wireSignerExit
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 256) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 248#64) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101) :
    RunToRet (some p)
      ⟨btcdAMD64CalcSignatureHashBase + 697, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧ t.regs 4 = sp + 256 ∧
      t.regs 5 = readLE m (sp + 240) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = r 0 ∧ t.regs 3 = 32 ∧ t.regs 1 = 32) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CalcSignatureHashBase
        btcdAMD64CalcSignatureHash.size) := Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
