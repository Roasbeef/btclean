import BtcLean.Impl.ISA.X86.ExecuteBaseCall

/-!
  # The x86-64 parser's argument spills

  Checked claims:
  * The linked guard and prologue save the receiver, both slices and
    the caller's frame pointer before the next return record is initialized.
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

/-- The parser saves its caller and all seven input words. -/
def parserSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 (storeLE 8 m (sp + 64) (r 5)) (sp + 240) (r 9)
  let b := storeLE 8 (storeLE 8 a (sp + 232) (r 8)) (sp + 224) (r 6)
  let c := storeLE 8 (storeLE 8 b (sp + 216) (r 7)) (sp + 208) (r 1)
  storeLE 8 (storeLE 8 c (sp + 200) (r 3)) (sp + 192) (r 0)

/-- In the ordinary stack case parseBaseSigVerifier reaches its record
initialization with the key and signature slices saved in the caller frame. -/
theorem parserStart
    (mapped : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 72).toNat)
    (top : r 4 = sp + 72) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 74 ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = sp + 64 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.mem = parserSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h1 := mapped.afterStore 8 (r 5) (safe.storeField 64 8 (by decide))
  x86_block h1
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h2 := h1.afterStore 8 (r 9) (safe.storeField 240 8 (by decide))
  x86_block h2
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h3 := h2.afterStore 8 (r 8) (safe.storeField 232 8 (by decide))
  x86_block h3
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h4 := h3.afterStore 8 (r 6) (safe.storeField 224 8 (by decide))
  x86_block h4
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h5 := h4.afterStore 8 (r 7) (safe.storeField 216 8 (by decide))
  x86_block h5
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h6 := h5.afterStore 8 (r 1) (safe.storeField 208 8 (by decide))
  x86_block h6
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h7 := h6.afterStore 8 (r 3) (safe.storeField 200 8 (by decide))
  x86_block h7
  simp only [zeroAdd, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
