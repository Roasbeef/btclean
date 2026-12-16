import BtcLean.Impl.ISA.RV64.ExecuteSigningResetCall
import BtcLean.Impl.ISA.HashInitial

/-!
  # Eight checked SHA-256 limb writes

  Checked claims:
  * The signed immediates are the eight specification words.
  * The stores touch only the chaining state and retain the link.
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

private theorem afterWrite {off pc value : Word} {n : Nat} {post : State → Prop}
    (image : Mapped btcdRV64ShaResetBase btcdRV64ShaReset m)
    (safe : DisjointRead sp 120 btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0)
    (fits : off.toNat + n ≤ 120) (width : n = 1 ∨ n = 4 ∨ n = 8)
    (slot : off.toNat % n = 0)
    (next : Mapped btcdRV64ShaResetBase btcdRV64ShaReset (storeLE n m (sp + off) value) →
      CheckedArrives p ⟨pc, r, storeLE n m (sp + off) value⟩ post) :
    DataAccess p.writable (sp + off) n ∧
      CheckedArrives p ⟨pc, r, storeLE n m (sp + off) value⟩ post :=
  ⟨Spend.rvSlot write aligned fits width slot,
    next (image.afterStore n value (by
      have gap := safe.storeField off.toNat n fits
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
      exact gap))⟩

/-- Each signed extension is stored as its low four bytes. -/
def resetLimb (i : Fin 8) : Word :=
  (Sha256.initialHash[i.val]'i.isLt).toBitVec.signExtend 64

/-- The eight consecutive word stores install the SHA-256 initial state. -/
def resetWords (m : Memory) (a : Word) : Memory :=
  let w := storeLE 4 m a (resetLimb 0)
  let w := storeLE 4 w (a + 4) (resetLimb 1)
  let w := storeLE 4 w (a + 8) (resetLimb 2)
  let w := storeLE 4 w (a + 12) (resetLimb 3)
  let w := storeLE 4 w (a + 16) (resetLimb 4)
  let w := storeLE 4 w (a + 20) (resetLimb 5)
  let w := storeLE 4 w (a + 24) (resetLimb 6)
  storeLE 4 w (a + 28) (resetLimb 7)

/-- The measured sequence of LUI, ADDIW and SW instructions reaches
the counter reset with the actual initial words and receiver intact. -/
theorem resetStore (mapped : Mapped btcdRV64ShaResetBase btcdRV64ShaReset m)
    (ex : TextAccess p btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (safe : DisjointRead sp 120 btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0)
    (receiver : r 10 = sp) :
    CheckedArrives p ⟨btcdRV64ShaResetBase + 108, r, m⟩ (fun t =>
      t.pc = btcdRV64ShaResetBase + 204 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = sp ∧ t.mem = resetWords m sp) := by
  rv_block mapped
  rw [receiver]
  refine ⟨⟨Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 4 ∣ 8)
    (Nat.dvd_of_mod_eq_zero aligned)), by simpa using write.field 0 4 (by decide)⟩, ?_⟩
  have mapped := mapped.afterStore 4 (resetLimb 0) (show DisjointRead sp 4 _ _ from by
    simpa using safe.storeField 0 4 (by decide))
  iterate 7
    rv_block mapped
    rw [receiver]
    apply afterWrite mapped safe write aligned (by decide) (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, receiver, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
