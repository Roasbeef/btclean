import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.RV64.ExecuteVerifierSave

/-!
  # The RV64 verifier constructor's return-value spills

  Checked claims:
  * All fourteen stores use the parser's live register result.
  * The subsequent copy starts with both source and destination addresses.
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

variable {w : Bool} {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

set_option maxHeartbeats 1200000 in
-- The linked sequence contains thirteen doubleword stores and one word store.
/-- After the parser returns, the constructor spills its fields,
preserves the error pair, and computes the two record pointers. -/
theorem verifierSpill
    (mapped : Mapped (makerBase w) (maker w) m)
    (ex : TextAccess p (makerBase w) (maker w).size)
    (safe : DisjointRead sp 584 (makerBase w) (maker w).size)
    (write : Span p.writable sp 584) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨makerBase w + 132, r, m⟩ (fun t =>
      t.pc = makerBase w + 170 ∧
      t.mem = saveVerifier m sp r ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 6 = sp + 64 ∧ t.regs 7 = sp + 176 ∧
      t.regs 22 = r 22 ∧ t.regs 23 = r 23) := by
  cases w <;> dsimp only [makerBase, maker] at *
  all_goals
    iterate 13
      rv_block mapped
      simp only [top, store64]
      apply frameStore mapped safe write aligned (by decide) (by decide)
      intro mapped
    rv_block mapped
    rw [top]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have mapped := mapped.afterStore 4 (r 21) (safe.storeField 280 4 (by decide))
    rv_block mapped 170
    simp only [top]
    exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
