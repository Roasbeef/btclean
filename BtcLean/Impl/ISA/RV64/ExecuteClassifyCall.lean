import BtcLean.Impl.ISA.RV64.ExecuteVerifierRoute

/-!
  # The RV64 failures through the linked error classifier

  Checked claims:
  * The linked trampoline passes the saved parse error and allocation pointer.
  * A negative classification of a non-nil error skips the signature verifier.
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

/-- On the allocator's actual return the caller passes the saved
interface and fresh target through the classifier trampoline. -/
theorem callErrorsAs (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (jump : Mapped btcdRV64ErrorsAsTrampolineBase btcdRV64ErrorsAsTrampoline m)
    (jumpEx : TextAccess p btcdRV64ErrorsAsTrampolineBase btcdRV64ErrorsAsTrampoline.size)
    (read : Span p.readable sp 736) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1996, r, m⟩ (fun t =>
      t.pc = btcdRV64ErrorsAsBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 2016 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (sp + 384) 8 ∧
      t.regs 11 = readLE m (sp + 728) 8 ∧ t.regs 12 = btcdRV64ScriptErrorPointerTypeBase ∧
      t.regs 13 = r 10 ∧ t.mem = m) := by
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  change CheckedArrives p ⟨btcdRV64ErrorsAsTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- When the class test fails but the incoming interface is non-nil,
the caller supplies zero without calling the signature verifier. -/
theorem skipSigVerifierWith
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (no : r 10 &&& 0xff = 0)
    (bad : readLE m (sp + 384) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2016, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2054 ∧ t.regs 10 = 0 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 11 = readLE m (sp + 360) 8 ∧
      t.regs 13 = readLE m (sp + 384) 8 ∧ t.regs 16 = readLE m (sp + 1096) 8 ∧
      t.mem = m) := by
  rv_block mapped
  rw [no, ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (fun h => bad (beq_iff_eq.mp h))]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The same holds for a class test that returns zero in the whole register. -/
theorem skipSigVerifier (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (no : r 10 = 0) (bad : readLE m (sp + 384) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2016, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2054 ∧ t.regs 10 = 0 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 11 = readLE m (sp + 360) 8 ∧
      t.regs 13 = readLE m (sp + 384) 8 ∧ t.regs 16 = readLE m (sp + 1096) 8 ∧
      t.mem = m) :=
  skipSigVerifierWith mapped ex read aligned top (by rw [no]; rfl) bad

end BtcLean.Impl.ISA.RV64.Execute
