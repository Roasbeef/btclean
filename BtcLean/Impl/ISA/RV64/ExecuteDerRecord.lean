import BtcLean.Impl.ISA.RV64.ExecuteRecordError

/-!
  # RV64 forwarding of the boxed DER error

  Checked claims:
  * The non-nil script error selects the existing record-clear block.
  * After the clear, the verifier returns this exact error pair
    through the constructor link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open SpendImages TokenizerImages Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The script-error tag takes the record-clear branch without
examining either of the script slices. -/
theorem derSelect
    (code : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (tag : r 11 = btcdRV64ErrorITabBase) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 134, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase + 356 ∧ t.regs = r ∧ t.mem = m) := by
  rv_block code
  rw [tag, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- With a cleared local record, the enclosing parser restores its
caller and forwards the incoming error tag and pointer. -/
theorem derRecord
    (code : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m sp 8 = btcdRV64NewBaseSigVerifierBase + 132)
    (top : r 2 = sp) (empty : ∀ i, i < 14 → readLE m (sp + word (64 + 8 * i)) 8 = 0) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigVerifierBase + 416, r, m⟩ (fun t =>
      t.pc = btcdRV64NewBaseSigVerifierBase + 132 ∧ t.regs 2 = sp + 176 ∧
      t.regs 27 = r 27 ∧ t.mem = m ∧ RecordWords r 0 false t.regs ∧
      t.regs 22 = r 11 ∧ t.regs 23 = r 12) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigVerifierBase
        btcdRV64ParseBaseSigVerifier.size) := Need.some.mpr ex
  rv_block code
  rw [top, saved]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
    by decide, rfl, trivial, trivial, ?_, trivial⟩
  all_goals first
    | exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
    | exact ⟨empty 0 (by decide), empty 1 (by decide), rfl, rfl, empty 4 (by decide), rfl, rfl,
        empty 7 (by decide), rfl, rfl, empty 10 (by decide), rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
