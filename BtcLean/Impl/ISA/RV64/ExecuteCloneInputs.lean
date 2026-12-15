import BtcLean.Impl.ISA.RV64.ExecuteCloneClear

/-!
  # Assembling the copied header on RV64

  Checked claims:
  * The helper initializes the message from the original transaction fields.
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

/-- Source version, paired tables and lengths, and transaction lock time. -/
def cloneHeader (m : Memory) (sp tx out : Word) : Memory :=
  let n := readLE m (sp + 64) 8
  let k := readLE m (sp + 56) 8
  let ptr := readLE m (sp + 224) 8
  let lock := readLE m (tx + 56) 4
  let m := storeLE 4 m (sp + 136) (((readLE m tx 4).truncate 32).signExtend 64)
  let m := storeLE 8 m (sp + 144) ptr
  let m := storeLE 8 m (sp + 152) n
  let m := storeLE 8 m (sp + 160) n
  let m := storeLE 8 m (sp + 168) out
  let m := storeLE 8 m (sp + 176) k
  let m := storeLE 8 m (sp + 184) k
  storeLE 4 m (sp + 192) lock

/-- Both table pointers and lengths fit within the local frame. -/
theorem cloneHeader_frame {tx out : Word} :
    Framed m (cloneHeader m sp tx out) sp 200 := by
  unfold cloneHeader
  iterate 8 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The version and lock time come from the saved transaction. -/
theorem cloneInputs {tx : Word}
    (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (safe : DisjointRead sp 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (write : Span p.writable sp 248) (read : Span p.readable sp 248)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (slot : readLE m (sp + 240) 8 = tx) (field : DataAccess p.readable tx 4)
    (lock : DataAccess p.readable (tx + 56) 4)
    (apart : DisjointRead sp 248 (tx + 56) 4) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 150, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 182 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = tx ∧ t.regs 10 = r 10 ∧
      t.mem = cloneHeader m sp tx (r 10)) := by
  rv_block mapped
  simp only [top, slot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), field,
    Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have next := mapped.afterStore 4 (((readLE m tx 4).truncate 32).signExtend 64)
     (safe.storeField 136 4 (by decide))
  iterate 6
    rv_block next
    simp (disch := decide) only [top, store64, DisjointRead.read_field]
    try refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  rv_block next
  simp only [top]
  refine ⟨lock, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 248) :
      DisjointRead (sp + off) n (tx + 56) 4 := by
    simpa using apart.storeField off.toNat n fits
  iterate 7 rw [DisjointRead.read_store (field _ _ (by decide))]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
