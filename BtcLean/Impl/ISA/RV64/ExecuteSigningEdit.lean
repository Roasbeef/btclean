import BtcLean.Impl.ISA.RV64.ExecuteSigningMode

/-!
  # Mode-specific output lengths in the signing transaction

  Checked claims:
  * NONE clears the output count and begins the sequence pass.
  * SINGLE checks the output capacity, sets the count and begins the blank output pass.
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

/-- NONE writes zero at the output length and restores the input length. -/
theorem signingNoOutputs
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296) (read : Span p.readable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 376, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 754 ∧ t.regs 2 = sp ∧
      t.regs 5 = readLE m (sp + 88) 8 ∧ t.regs 6 = 0 ∧
      t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧ t.mem = storeLE 8 m (sp + 112) 0) := by
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have next := mapped.afterStore 8 0 (safe.storeField 112 8 (by decide))
  rv_block next
  simp (disch := decide) only [top, DisjointRead.read_field]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- SINGLE checks that the chosen output exists, shortens the vector
after it, and starts a fresh output cursor at zero. -/
theorem signingOneOutput
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296) (read : Span p.readable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (fit : (r 9 + 1).toNat ≤ (readLE m (sp + 120) 8).toNat) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 392, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 614 ∧ t.regs 2 = sp ∧
      t.regs 5 = 0 ∧ t.regs 6 = r 9 + 1 ∧ t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m (sp + 112) (r 9 + 1)) := by
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using fit)]
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have next := mapped.afterStore 8 (r 9 + 1) (safe.storeField 112 8 (by decide))
  rv_block next
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
