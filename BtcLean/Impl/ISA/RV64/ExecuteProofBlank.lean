import BtcLean.Impl.ISA.RV64.ExecuteLegacyDigestCall

/-!
  # The RV64 signature verification record

  Checked claims:
  * Thirteen aligned stores clear the complete local record.
  * The stack pointer, thread and returned digest registers are unchanged.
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

/-- The base verifier clears all 104 bytes of the verification record. -/
def proofBlank (m : Memory) (sp : Word) : Memory :=
  let m := storeLE 8 m (sp + 56) 0
  let m := storeLE 8 m (sp + 64) 0
  let m := storeLE 8 m (sp + 72) 0
  let m := storeLE 8 m (sp + 80) 0
  let m := storeLE 8 m (sp + 88) 0
  let m := storeLE 8 m (sp + 96) 0
  let m := storeLE 8 m (sp + 104) 0
  let m := storeLE 8 m (sp + 112) 0
  let m := storeLE 8 m (sp + 120) 0
  let m := storeLE 8 m (sp + 128) 0
  let m := storeLE 8 m (sp + 136) 0
  let m := storeLE 8 m (sp + 144) 0
  storeLE 8 m (sp + 152) 0

/-- Every checked store below is confined to the same record, leaving
the caller's own link and its saved receiver unchanged. -/
theorem proofWord {off v : Word} (fits : (off - 56).toNat + 8 ≤ 104)
    (prev : Framed m heap (sp + 56) 104) :
    Framed m (storeLE 8 heap (sp + off) v) (sp + 56) 104 := by
  have eq : sp + 56 + (off - 56) = sp + off := by
    rw [BitVec.add_assoc, BitVec.add_comm (56 : Word), BitVec.sub_add_cancel]
  exact eq ▸ (Framed.write (v := v) fits prev)

/-- The clear leaves every read outside the local record intact. -/
theorem proofBlank_frame : Framed m (proofBlank m sp) (sp + 56) 104 := by
  unfold proofBlank
  iterate 13 apply proofWord (by decide)
  exact fun _ _ _ => rfl

/-- From the actual digest return, the base verifier prepares the
record at SP + 56 while keeping the three digest registers live. -/
theorem proofClear
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (safe : DisjointRead sp 160 btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase + 76, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 134 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 5 = sp + 56 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.mem = proofBlank m sp) := by
  iterate 13
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
