import BtcLean.Impl.ISA.RV64.VerifyCopyPayload

/-!
  # Advancing the RV64 saved stack cursors

  Both the inline byte store and the bulk copy resume with the
  destination in a5. The verifier compares the next source slot
  with the original end of the stack.

  Checked claims:
  * The finish pointer advances by the copied length.
  * Both slots advance by 24 bytes before the test for another element.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard : Word}

/-- After the copy, the linked verifier publishes the new end pointer.
It advances both slots and either starts the next element or installs
the complete saved vector. -/
theorem advanceCopy (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (live : Live r sp guard regs) (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 820, regs, m⟩ (fun t =>
      t.pc = (if regs 27 = regs 22 + 24 then base + 956 else base + 834) ∧
      t.mem = store64 m (regs 21 + 8) (regs 15 + regs 25) ∧ Live r sp guard t.regs ∧
      t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧ t.regs 27 = regs 27 ∧
      t.regs 21 = regs 21 + 24 ∧ t.regs 22 = regs 22 + 24) := by
  rv_block mapped
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have current : Text.Mapped base verdictCode
      (store64 m (regs 21 + 8) (regs 15 + regs 25)) := by
    apply Scan.Framed.mapped _ safe mapped
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  rv_block current
  refine ⟨_, .refl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live

end BtcLean.Impl.ISA.RV64.Verify
