import BtcLean.Impl.ISA.RV64.ExecuteEmptyResult
import BtcLean.Impl.ISA.RV64.ExecuteProofBranch
import BtcLean.Impl.ISA.RV64.ExecuteSigDecision

/-!
  # The RV64 CHECKSIG opcode tests the result byte

  Checked claims:
  * Only the low byte of the result register matters.
  * The branch for an empty signature finds the free slot at every depth.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {vm main sp : Word} {d : Nat}

private def testAt := btcdRV64OpcodeCheckSigBase + 2054

private def testCode := isa_region btcdRV64OpcodeCheckSig 2054 162

private theorem testSite
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    Mapped testAt testCode.val m ∧ TextAccess p testAt testCode.val.size := by
  rw [testCode.property]
  exact ⟨region_mapped mapped 2054 162,
    ⟨by decide, region_span ex.2 (off := 2054) (len := 162) (by decide)⟩⟩

/-- A nonzero result byte leads to the allocation of the true item. -/
theorem testTrue (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (yes : r 10 &&& 0xff = 1) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2054, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2172 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt, _, _⟩ _
  rv_block code
  rw [ite_eq_left (by rw [yes]; decide)]
  rv_block code
  rw [ite_eq_left (by rw [yes]; decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- A zero result byte leads to the test of the NULLFAIL flag. -/
theorem testFalse (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (engine : r 16 = vm) (result : r 10 &&& 0xff = 0)
    (legacy : readLE m (vm + 424) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2054, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2078 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 5 = 0 ∧ t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt, _, _⟩ _
  rv_block code
  rw [ite_eq_right (by rw [result]; decide)]
  rv_block code
  rw [engine, legacy]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block code
  rw [ite_eq_right (by rw [result]; decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, engine, result, rfl⟩

/-- The branch for an empty signature finds the free slot above `d` items. -/
theorem emptySlot (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (link : DataAccess p.readable (sp + 1096) 8)
    (saved : readLE m (sp + 1096) 8 = vm)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    {rows : Nat}
    (head : SliceAt m (vm + 288) main (word d) (word rows)) (room : d < rows)
    (wide : rows < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2384, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2466 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.regs 10 = main ∧ t.regs 11 = word (d + 1) ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = word rows := by simpa [BitVec.add_assoc] using head.2.2
  have fresh : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  rv_block mapped
  rw [top, saved, depth, data, cap, fresh]
  refine ⟨link, Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have fit : (word (d + 1)).toNat = d + 1 := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [fit, ite_eq_left (decide_eq_true (show d + 1 ≤ (word rows).toNat by
    rw [word, BitVec.toNat_ofNat]
    omega))]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
