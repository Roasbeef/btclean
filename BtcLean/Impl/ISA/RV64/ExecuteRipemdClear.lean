import BtcLean.Impl.ISA.RV64.ExecuteRipemdStart
import BtcLean.Impl.ISA.RV64.ExecuteShaClear

/-!
  # RV64 Ripemd160 clears the return area and digest

  Checked claims:
  * Twenty stores clear the wrapper result in the caller's frame.
  * Thirteen doubleword stores clear all 104 bytes of the digest.
  * Every store remains within the local and caller frame bounds.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- A permitted store into the wrapper frame preserves the mapped text
and allows the next checked block to start at the resulting memory. -/
theorem ripemdStore {off pc value : Word} {n : Nat} {post : State → Prop}
    (image : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (fits : off.toNat + n ≤ 208) (width : n = 1 ∨ n = 4 ∨ n = 8)
    (slot : off.toNat % n = 0)
    (next : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 (storeLE n m (sp + off) value) →
      CheckedArrives p ⟨pc, r, storeLE n m (sp + off) value⟩ post) :
    DataAccess p.writable (sp + off) n ∧
      CheckedArrives p ⟨pc, r, storeLE n m (sp + off) value⟩ post :=
  ⟨Spend.rvSlot write aligned fits width slot,
    next (image.afterStore n value (by
      have gap := safe.storeField off.toNat n fits
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
      exact gap))⟩

/-- The unrolled byte stores clear the caller's twenty output bytes. -/
theorem ripemdClear (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (area : r 5 = sp + 176) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base + 128 ∧ t.regs = r ∧
      t.mem = shaClearBytes m (sp + 176) 20) := by
  iterate 20
    rv_block mapped
    simp only [area, BitVec.add_assoc, BitVec.reduceAdd]
    apply ripemdStore mapped safe write aligned (by decide) (by decide) (by decide)
    intro mapped
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  simp [shaClearBytes, word, BitVec.add_assoc]

/-- The first n doublewords of the receiver hold zero. -/
def clearReceiver (m : Memory) (sp : Word) : Nat → Memory
  | 0 => m
  | n + 1 => storeLE 8 (clearReceiver m sp n) (sp + word (64 + 8 * n)) 0

/-- The checked stores clear all thirteen doublewords before the
chaining words are installed. -/
theorem ripemdBuffer (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base + 128, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base + 186 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = sp + 64 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = clearReceiver m sp 13) := by
  iterate 13
    rv_block mapped
    simp only [top, BitVec.reduceAdd, store64]
    apply ripemdStore mapped safe write aligned (by decide) (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
