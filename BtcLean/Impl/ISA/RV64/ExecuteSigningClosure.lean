import BtcLean.Impl.ISA.RV64.ExecuteSigningBuffer
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # RV64 signing callback setup

  Checked claims:
  * The caller saves the returned pointer and captures the working transaction.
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

/-- The three full words name the returned buffer, the callback and
the working transaction, in the order of the caller's stores. -/
def signingClosure (m : Memory) (sp out : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 232) out)
    (sp + 208) btcdRV64CalcSignatureHashFuncBase) (sp + 216) (sp + 72)

/-- The checked captures preserve the stack and thread registers. -/
theorem signingCapture
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 472, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 490 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = signingClosure m sp (r 10)) := by
  rv_block mapped
  simp only [top, store64]
  iterate 2
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
    rv_block mapped
    simp only [top, store64]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
