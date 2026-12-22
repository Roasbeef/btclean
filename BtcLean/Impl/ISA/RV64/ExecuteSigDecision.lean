import BtcLean.Impl.ISA.RV64.ExecuteClassifyCall
import BtcLean.Impl.ISA.RV64.ExecuteEqualStore

/-!
  # The RV64 CHECKSIG result and capacity tests

  Checked claims:
  * The measured NULLFAIL mask suffices without clearing other flags.
  * A zero result, no Taproot context and clear flags select the
    empty slice without allocation.
  * The linked capacity check selects the in-place stores when
    the main stack has room for one more item.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

private def testAt := btcdRV64OpcodeCheckSigBase + 2054

private def testCode := isa_region btcdRV64OpcodeCheckSig 2054 162

private theorem testSite
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    Mapped testAt testCode.val m ∧ TextAccess p testAt testCode.val.size := by
  rw [testCode.property]
  exact ⟨region_mapped mapped 2054 162,
    ⟨by decide, region_span ex.2 (off := 2054) (len := 162) (by decide)⟩⟩

/-- A zero result and a nil Taproot context reach the legacy flag test. -/
theorem sigContext (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (engine : r 16 = vm) (result : r 10 = 0)
    (legacy : readLE m (vm + 424) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2054, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2078 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 5 = 0 ∧ t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt, _, _⟩ _
  rv_block code
  rw [result, ite_eq_right (by decide)]
  rv_block code
  rw [engine, legacy]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block code
  exact ⟨_, .refl, rfl, rfl, rfl, engine, rfl, rfl⟩

/-- With clear legacy flags, a false verdict selects a zero pointer
and a zero width for publication. -/
theorem sigFalseWith {bits : Word}
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (engine : r 16 = vm) (result : r 5 = 0)
    (off : readLE m vm 4 = bits)
    (mask : (bits &&& 512) = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2078, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 10 = 0 ∧ t.regs 5 = 0 ∧ t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt + 24, _, _⟩ _
  rv_block code
  rw [engine, off]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot read aligned (off := 0) (n := 4) (by decide) (by decide) (by decide)
  rw [ite_eq_left (by rw [mask]; decide)]
  rv_block code
  rw [result, ite_eq_right (by decide)]
  rv_block code
  exact ⟨_, .refl, rfl, rfl, rfl, engine, rfl, rfl, rfl⟩

/-- The all-clear flag word permits the same empty result slice. -/
theorem sigFalse (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (engine : r 16 = vm) (result : r 5 = 0)
    (off : readLE m vm 4 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2078, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 10 = 0 ∧ t.regs 5 = 0 ∧ t.mem = m) :=
  sigFalseWith mapped ex read aligned engine result off (by decide)

variable {main : Word} {d slots : Nat}

/-- Reading the three live main-stack words selects the
in-place branch when the incremented depth fits the allocation. -/
theorem sigRoom (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (receiver : r 16 = vm)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (head : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (fit : slots < 2 ^ 64) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2196, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2284 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 5 = r 5 ∧ t.regs 7 = main ∧ t.regs 11 = word (d + 1) ∧
      t.regs 10 = r 10 ∧
      t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using head.2.2
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt + 142, _, _⟩ _
  rv_block code
  rw [receiver, depth, data, cap]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have fresh : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  rw [fresh]
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt
    (show d + 1 < 2 ^ 64 by omega)]
  rw [ite_eq_left (decide_eq_true (show d + 1 ≤ slots by omega))]
  exact ⟨_, .refl, rfl, rfl, rfl, receiver, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
