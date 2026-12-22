import BtcLean.Impl.ISA.X86.ExecuteCheckSigSave

/-!
  # Selecting the legacy verifier for x86-64 CHECKSIG

  Checked claims:
  * With bit 20 clear, no witness program and no Taproot state, the
    handler reaches the first clear loop on a nonempty signature.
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

/-- Only bit 20 of the flag field needs to be clear to select legacy
processing when both witness pointers are nil and the signature is nonempty. -/
theorem selectLegacyWith {bits : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp + 296) (engine : r 9 = vm)
    (access : UserSpan p.readable vm 440)
    (program : readLE m (vm + 392) 8 = 0) (flags : readLE m (vm + 0) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false)
    (taproot : readLE m (vm + 424) 8 = 0) (nonempty : r 3 ≠ 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 154, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 475 ∧
      t.regs 4 = sp + 296 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = vm ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 2 = sp + 720 ∧ t.regs 10 = 4 ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [program, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [flags, ite_eq_left (by simpa using clear)]
  x86_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [taproot, ite_eq_right (by decide)]
  x86_block mapped
  rw [ite_eq_right (by simpa using nonempty)]
  x86_block mapped 475
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, engine, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The clear-flags caller enters the legacy branch for a nonempty signature. -/
theorem selectLegacy (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp + 296) (engine : r 9 = vm)
    (access : UserSpan p.readable vm 440)
    (program : readLE m (vm + 392) 8 = 0) (flags : readLE m (vm + 0) 4 = 0)
    (taproot : readLE m (vm + 424) 8 = 0) (nonempty : r 3 ≠ 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 154, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 475 ∧
      t.regs 4 = sp + 296 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = vm ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 2 = sp + 720 ∧ t.regs 10 = 4 ∧ t.mem = m) :=
  selectLegacyWith mapped ex top engine access program flags rfl taproot nonempty

end BtcLean.Impl.ISA.X86.Execute
