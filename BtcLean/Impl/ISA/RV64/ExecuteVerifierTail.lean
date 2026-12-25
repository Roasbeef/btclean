import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.RV64.ExecuteVerifierGroup

/-!
  # Final zero stores in the RV64 verifier constructor

  Checked claims:
  * Both result paths end the clear with four stores and keep
    every register unchanged.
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

/-- Both exits finish the clear with four final stores. No register
changes during these last stores. -/
theorem zeroVerifierTail
    (mapped : Mapped (makerBase w) (maker w) m)
    (ex : TextAccess p (makerBase w) (maker w).size)
    (safe : DisjointRead sp 32 (makerBase w) (maker w).size)
    (write : Span p.writable sp 32) (aligned : sp.toNat % 8 = 0)
    (dst : r 5 = sp) (ok : Bool) :
    CheckedArrives p
      ⟨makerBase w + (if ok then 410 else 334), r, m⟩ (fun t =>
        t.pc = makerBase w + (if ok then 426 else 350) ∧
        t.mem = verifierBlank m sp 4 ∧ t.regs = r) := by
  cases w <;> cases ok <;>
    simp only [makerBase, maker, Bool.false_eq_true, ↓reduceIte] at *
  all_goals
    rv_block mapped
    simp only [dst, store64]
    refine ⟨?_, ?_⟩
    · simpa using Spend.rvSlot (off := 0) (n := 8) write aligned (by decide) (by decide)
        (by decide)
    have mapped : Mapped _ _ (storeLE 8 m sp 0) := mapped.afterStore 8 0 (by
      have gap := safe.storeField 0 8 (by decide)
      rw [show sp + BitVec.ofNat 64 0 = sp from BitVec.add_zero sp] at gap
      exact gap)
    iterate 3
      rv_block mapped
      simp only [dst, store64]
      apply frameStore mapped safe write aligned (by decide) (by decide)
      intro mapped
    refine ⟨_, .refl, rfl, ?_, rfl⟩
    simp [verifierBlank, word]

end BtcLean.Impl.ISA.RV64.Execute
