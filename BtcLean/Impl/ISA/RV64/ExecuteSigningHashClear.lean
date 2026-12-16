import BtcLean.Impl.ISA.RV64.ExecuteSigningHashStart
import BtcLean.Impl.ISA.RV64.ExecuteShaClear

/-!
  # Clearing one digest word

  Checked claims:
  * Eight checked byte stores clear each consecutive result word.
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

private theorem afterByte {off pc : Word} {post : State → Prop}
    (image : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (safe : DisjointRead sp 8 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (write : Span p.writable sp 8) (aligned : sp.toNat % 8 = 0)
    (fits : off.toNat + 1 ≤ 8)
    (next : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw (storeLE 1 m (sp + off) 0) →
      CheckedArrives p ⟨pc, r, storeLE 1 m (sp + off) 0⟩ post) :
    DataAccess p.writable (sp + off) 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 m (sp + off) 0⟩ post :=
  ⟨Spend.rvSlot write aligned fits (by decide) (Nat.mod_one _),
    next (image.afterStore 1 0 (by
      have gap := safe.storeField off.toNat 1 fits
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
      exact gap))⟩


/-- One iteration writes all eight bytes and advances the cursor by eight. -/
theorem driverClear (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (safe : DisjointRead sp 8 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (write : Span p.writable sp 8) (aligned : sp.toNat % 8 = 0)
    (atWord : r 5 = sp) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 40, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 74 ∧ t.regs = put r 5 (sp + 8) ∧
      t.mem = shaClearBytes m sp 8) := by
  rv_block mapped
  simp only [atWord]
  refine ⟨⟨Nat.mod_one _, by simpa using write.field 0 1 (by decide)⟩, ?_⟩
  have mapped := mapped.afterStore 1 0 (show DisjointRead sp 1 _ _ from by
    simpa using safe.storeField 0 1 (by decide))
  iterate 7
    rv_block mapped
    simp only [atWord]
    apply afterByte mapped safe write aligned (by decide)
    intro mapped
  rv_block mapped 74
  simp only [atWord]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  simp [shaClearBytes, word]

end BtcLean.Impl.ISA.RV64.Execute
