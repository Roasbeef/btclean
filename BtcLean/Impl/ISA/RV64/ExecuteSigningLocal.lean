import BtcLean.Impl.ISA.RV64.ExecuteSigningCopy

/-!
  # The returned transaction enters the signing frame

  Checked claims:
  * All four-byte and eight-byte stores lie within the local header.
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

/-- The signing helper copies the returned eight registers into its own frame. -/
def signingBody (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 4 m (sp + 144) (r 10)
  let m := storeLE 8 m (sp + 152) (r 11)
  let m := storeLE 8 m (sp + 160) (r 12)
  let m := storeLE 8 m (sp + 168) (r 13)
  let m := storeLE 8 m (sp + 176) (r 14)
  let m := storeLE 8 m (sp + 184) (r 15)
  let m := storeLE 8 m (sp + 192) (r 16)
  storeLE 4 m (sp + 200) (r 17)

private theorem savedWord {off v : Word} {n : Nat} (fits : (off - 144).toNat + n ≤ 64)
    (prev : Framed m heap (sp + 144) 64) :
    Framed m (storeLE n heap (sp + off) v) (sp + 144) 64 := by
  have eq : sp + 144 + (off - 144) = sp + off := by
    rw [BitVec.add_assoc, BitVec.add_comm (144 : Word), BitVec.sub_add_cancel]
  exact eq ▸ (Framed.write (v := v) fits prev)

/-- All eight stores affect only the transaction header. -/
theorem signingBody_frame :
    Framed m (signingBody m sp r) (sp + 144) 64 := by
  unfold signingBody
  iterate 8 apply savedWord (by decide)
  exact fun _ _ _ => rfl

/-- The eight returned fields are copied at +136 with the measured widths. -/
theorem signingLocal
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead sp 296 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 136, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 152 ∧ t.regs = r ∧ t.mem = signingBody m sp r) := by
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have img := mapped.afterStore 4 (r 10) (safe.storeField 144 4 (by decide))
  iterate 6
    rv_block img
    simp only [top, store64]
    apply frameStore img safe write aligned (by decide) (by decide)
    intro img
  rv_block img
  rw [top]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
