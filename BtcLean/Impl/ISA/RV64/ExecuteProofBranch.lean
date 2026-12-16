import BtcLean.Impl.ISA.RV64.ExecuteProofReturn
import BtcLean.Impl.ISA.RV64.ExecuteSigStore

/-!
  # RV64 CHECKSIG reloads the selected caller

  Checked claims:
  * Either returned bit reaches the common result test.
  * Either returned bit reaches the common result test.
  * The actual restored signature length, engine and result select the true allocation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private def testAt := btcdRV64OpcodeCheckSigBase + 2048

private def testCode := isa_region btcdRV64OpcodeCheckSig 2048 148

private theorem testSite
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    Mapped testAt testCode.val m ∧ TextAccess p testAt testCode.val.size := by
  rw [testCode.property]
  exact ⟨region_mapped mapped 2048 148,
    ⟨by decide, region_span ex.2 (off := 2048) (len := 148) (by decide)⟩⟩

/-- The same two arguments are reloaded before either value is tested. -/
theorem proofReload (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (width : DataAccess p.readable (r 2 + 360) 8)
    (recv : DataAccess p.readable (r 2 + 1096) 8) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2048, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2054 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = readLE m (r 2 + 360) 8 ∧
      t.regs 16 = readLE m (r 2 + 1096) 8 ∧ t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt, _, _⟩ _
  rv_block code 6
  exact ⟨width, recv, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CHECKSIG reloads the actual arguments and tests the low returned bit.
Both nonzero branches reach the type load for a true item. -/
theorem proofBranch (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (yes : r 10 = 1) (width : DataAccess p.readable (r 2 + 360) 8)
    (recv : DataAccess p.readable (r 2 + 1096) 8) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2048, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2172 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 11 = readLE m (r 2 + 360) 8 ∧ t.regs 16 = readLE m (r 2 + 1096) 8 ∧ t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt, _, _⟩ _
  rv_block code
  rw [yes, ite_eq_left (by decide)]
  refine ⟨width, recv, ?_⟩
  rv_block code
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The true arm calls the linked allocator through the actual trampoline. -/
theorem proofObject (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2172, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 2184 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64TrueTypeBase ∧ t.mem = m) := by
  obtain ⟨code, access⟩ := testSite mapped ex
  change CheckedArrives p ⟨testAt + 124, _, _⟩ _
  rv_block code
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
