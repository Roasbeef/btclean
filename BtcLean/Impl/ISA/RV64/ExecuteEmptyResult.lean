import BtcLean.Impl.ISA.RV64.ExecuteEmptySignature
import BtcLean.Impl.ISA.RV64.ExecuteSigLeave

/-!
  # The RV64 nil-test and return for an empty signature

  The empty-signature arm has a separate capacity check and epilogue.
  It returns nil after pushing the empty Boolean slice.

  Checked claims:
  * A nil key-encoding result selects the first slot on an empty stack.
  * The handler returns through the saved dispatcher link.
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

variable {main : Word}

/-- A nil return reloads the engine and checks the available stack slot.
The array, incremented length and engine reach the branch's own stores. -/
theorem emptyRoom
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (nil : r 10 = 0)
    (link : DataAccess p.readable (sp + 1096) 8)
    (saved : readLE m (sp + 1096) 8 = vm)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (head : SliceAt m (vm + 288) main 0 1003) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2380, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2466 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.regs 10 = main ∧ t.regs 11 = 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = 0 := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using head.2.2
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, saved, depth, data, cap]
  refine ⟨link, Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The empty-signature epilogue returns nil through the saved dispatcher link. -/
theorem leaveEmptyCheckSig (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64OpcodeCheckSigBase + 2516, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 1056 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
