import BtcLean.Impl.ISA.RV64.CoreSha256.Program
import Mathlib.Tactic.FinCases

/-!
  # A fresh SHA-256 object in Core on RV64

  The constructor and `Reset` store the eight initial words and a zero count.

  Checked claims:
  * `leads_construct`, `leads_reset`: afterwards the object represents the
    empty message. The functions write only to the object and to their frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.Sha (Buffered Initial)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
/-- The constructor makes an object for the empty message. -/
theorem leads_construct (prog : Program p cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (ctx : Owned p.readable p.writable 8 (r 10, 104)) (gap : Apart (r 2 - 32#64, 32) (r 10, 104)) :
    Leads p lib ⟨coreRV64Sha256CtorBase, r, m⟩
      (Returned ⟨coreRV64Sha256CtorBase, r, m⟩ [(r 10, 104), (r 2 - 32#64, 32)] fun q heap =>
        q 10 = r 10 ∧ Buffered heap (r 10) []) := by
  have code := prog.methods .construct
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  rv_run code
  rv_run code
  rv_return
  refine ⟨trivial, Initial.buffered ⟨fun i => ?_, by simp only [readMemory]; rfl⟩⟩
  fin_cases i <;> simp only [Tokenizer.word, readMemory] <;> rfl

set_option maxRecDepth 65536 in
/-- `Reset` makes the object one for the empty message. -/
theorem leads_reset (prog : Program p cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (ctx : Owned p.readable p.writable 8 (r 10, 104)) (gap : Apart (r 2 - 32#64, 32) (r 10, 104)) :
    Leads p lib ⟨coreRV64Sha256ResetBase, r, m⟩
      (Returned ⟨coreRV64Sha256ResetBase, r, m⟩ [(r 10, 104), (r 2 - 32#64, 32)] fun q heap =>
        q 10 = r 10 ∧ Buffered heap (r 10) []) := by
  have code := prog.methods .reset
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  rv_run code
  rv_run code
  rv_return
  refine ⟨trivial, Initial.buffered ⟨fun i => ?_, by simp only [readMemory]; rfl⟩⟩
  fin_cases i <;> simp only [Tokenizer.word, readMemory] <;> rfl

end BtcLean.Impl.ISA.RV64.CoreSha256
