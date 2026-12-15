import BtcLean.Impl.ISA.X86.ExecuteVerifierRoute

/-!
  # The checked x86-64 error classification caller

  Checked claims:
  * The saved interface and allocated target reach the linked classifier.
  * A negative answer and a non-nil interface lead to the common result test.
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

/-- After allocation the checked caller passes the saved interface,
the pinned pointer type and the fresh target to errors.As. -/
theorem callErrorsAs
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable sp 736)
    (write : UserSpan p.writable sp 8) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2245, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ErrorsAsBase ∧
      t.mem = storeLE 8 m sp (btcdAMD64OpcodeCheckSigBase + 2277) ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + 384) 8 ∧ t.regs 3 = readLE m (sp + 728) 8 ∧
      t.regs 1 = btcdAMD64ScriptErrorPointerTypeBase ∧ t.regs 7 = r 0) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A failed classification and a non-nil error skip the verifier,
producing zero at the shared Boolean test with the two reloaded arguments. -/
theorem skipSigVerifier
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable sp 1104)
    (top : r 4 = sp) (no : r 0 = 0) (bad : readLE m (sp + 376) 8 ≠ 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2277, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2347 ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.regs 2 = readLE m (sp + 376) 8 ∧ t.regs 3 = readLE m (sp + 352) 8 ∧
      t.regs 9 = readLE m (sp + 1096) 8) := by
  x86_block mapped
  rw [no, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simpa using bad)]
  x86_block mapped
  exact ⟨(ex.2 2347 (by decide +kernel)).1, _, .refl,
    rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
