import BtcLean.Impl.ISA.RV64.ExecuteStripSave

/-!
  # Zeroing the separator filter's local tokenizer

  Checked claims:
  * Eleven aligned stores clear all 88 receiver bytes.
  * The caller still has the same original script words.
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

private theorem extend {a off : Word} {n : Nat} (next : off = BitVec.ofNat 64 n)
    (fits : n + 8 ≤ 2 ^ 64) :
    storeLE 8 (storeLE n m a 0) (a + off) 0 = storeLE (n + 8) m a 0 := by
  rw [next, clear_adjacent _ _ _ _ fits]

private theorem cleared {n : Nat} {pc : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (fits : 88 + n ≤ 225)
    (next : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw
        (storeLE n m (sp + 88) 0) →
      CheckedArrives p ⟨pc, r, storeLE n m (sp + 88) 0⟩ post) :
    CheckedArrives p ⟨pc, r, storeLE n m (sp + 88) 0⟩ post :=
  next (mapped.afterStore n 0 (safe.storeField 88 n fits))

/-- The checked stores at offsets 68 through 108 clear the entire
receiver before the slice header is initialized. -/
theorem stripClear
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 64, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase + 112 ∧ t.regs = put r 5 (sp + 88) ∧
      t.mem = storeLE 88 m (sp + 88) 0) := by
  have span : Span p.writable (sp + 88) 88 := write.field 88 88 (by decide)
  have baseAlign := (Spend.rvSlot (off := 88) (n := 8) write aligned
    (by decide) (by decide) (by decide)).1
  rv_block mapped
  simp only [top, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 10
    apply cleared mapped safe (by decide)
    intro image
    rv_block image
    simp only [← BitVec.add_assoc sp 88, store64]
    refine ⟨Spend.rvSlot span baseAlign (by decide) (by decide) (by decide), ?_⟩
    rw [extend (by decide) (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
