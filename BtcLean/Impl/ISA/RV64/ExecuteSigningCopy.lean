import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect

/-!
  # From the RV64 separator return to the transaction clone

  Checked claims:
  * The filtered slice is retained beside the saved index and method.
  * The actual linked call receives the saved transaction pointer.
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

/-- The three returned registers are saved in the client's own frame. -/
def signingScript (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 136) (r 10)
  let m := storeLE 8 m (sp + 64) (r 11)
  storeLE 8 m (sp + 56) (r 12)

/-- Saving the three words affects only the local stack region. -/
theorem signingScript_frame : Framed m (signingScript m sp r) sp 144 := by
  unfold signingScript
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The ordinary signing continuation retains the measured program
and invokes the shallow transaction copy with the saved receiver. -/
theorem signingCopy
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296) (read : Span p.readable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 124, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase ∧ t.regs 1 = btcdRV64CalcSignatureHashBase + 136 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = signingScript m sp r ∧
      t.regs 10 = readLE m (sp + 280) 8) := by
  iterate 3
    rv_block mapped
    simp only [top, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [top]
  have tx : readLE (signingScript m sp r) (sp + 280) 8 = readLE m (sp + 280) 8 := by
    simp (disch := decide) only [signingScript, DisjointRead.read_field]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, rfl, top, rfl, rfl, tx⟩

end BtcLean.Impl.ISA.RV64.Execute
