import BtcLean.Impl.ISA.RV64.ExecuteSigningAnyone

/-!
  # Replacing the input header under ANYONECANPAY

  Checked claims:
  * The original table and capacity supply the selected pointer and remaining room.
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

/-- The three stores address the pointer, length and remaining capacity. -/
def signingOne (m : Memory) (sp addr cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 80) addr) (sp + 88) 1) (sp + 96) cap

/-- Only the input slice changes during the three writes. -/
theorem signingOne_frame {addr cap : Word} :
    Framed m (signingOne m sp addr cap) (sp + 80) 24 := by
  intro x k gap
  have a := gap.storeField 0 8 (by decide)
  have b := gap.storeField 8 8 (by decide)
  have c := gap.storeField 16 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c
  erw [signingOne, c.read_store, b.read_store, a.read_store]

/-- The selected pointer is offset by eight times the input index,
with length one and the original remaining capacity. -/
theorem signingAnyoneStore
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable sp 296)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 440, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 460 ∧ t.regs 2 = sp ∧
      t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = signingOne m sp (readLE m (sp + 80) 8 + (r 9 <<< 3)) (r 6 - r 9)) := by
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 2
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
    rv_block mapped
    simp only [top, store64]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, top, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
