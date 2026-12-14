import BtcLean.Impl.ISA.X86.ExecuteRipemdFrame

/-!
  # The x86-64 Ripemd160 wrapper frame

  Checked claims:
  * The linked guard check and prologue save RBP and the argument
    pointer, then clear the entire 20-byte return buffer.
  * Every store stays inside the wrapper's caller and local frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The wrapper saves the two pointers and clears its output with
two overlapping 16-byte stores. -/
def ripemdSave (m : Memory) (sp bp src : Word) : Memory :=
  let saved := storeLE 8 (storeLE 8 m (sp + 168) bp) (sp + 208) src
  let first := storeLE 8 (storeLE 8 saved (sp + 184) 0) (sp + 192) 0
  storeLE 8 (storeLE 8 first (sp + 188) 0) (sp + 196) 0

/-- The linked Ripemd160 entry takes the normal stack branch and
sets up the wrapper's return area without changing the input slice. -/
theorem ripemdStart (mapped : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 m)
    (ex : UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
    (write : UserSpan p.writable sp 216)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (top : r 4 = sp + 176) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64Ripemd160Base, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Ripemd160Base + 51 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 168 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.mem = ripemdSave m sp (r 5) (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have pushed := mapped.afterStore 8 (r 5) (safe.storeField 168 8 (by decide))
  x86_block pushed
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := pushed.afterStore 8 (r 0) (safe.storeField 208 8 (by decide))
  x86_block saved
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := saved.afterStore 8 0 (safe.storeField 184 8 (by decide))
  have b := a.afterStore 8 0 (safe.storeField 192 8 (by decide))
  x86_block b
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, lo, hi, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
