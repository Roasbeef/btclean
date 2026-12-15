import BtcLean.Impl.ISA.X86.EvalCheckerKeyCopy

/-!
  # Reading the copied key tag on x86-64

  The checker loads the tag from its local copy. Compressed keys
  fall through. The long forms take a second range test and tag 4
  needs one more comparison against AL.

  Checked claims:
  * Each supported shape determines both the tag and word count.
  * All five tags reach the first signature endpoint load at +167.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

/-- A matching key has one of the five supported tags and a whole-word
prefix of four or eight words followed by one byte. -/
theorem keyLayout {tag : UInt8} {rest : List UInt8} (ok : Spend.HasKeyShape (tag :: rest)) :
    (tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 6 ∨ tag = 7) ∧
    ∃ count, (tag :: rest).length = 8 * count + 1 ∧ (count = 4 ∨ count = 8) := by
  rw [Spend.HasKeyShape, Spend.keySize] at ok
  split at ok
  · rename_i small
    exact ⟨small.imp_right Or.inl, 4, ok, .inl rfl⟩
  split at ok
  · rename_i large
    exact ⟨.inr (.inr large), 8, ok, .inr rfl⟩
  simp at ok

/-- Reading the local tag reaches the signature load on both the
compressed and long paths. It preserves all active checker fields. -/
theorem copiedTag (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (tag : UInt8) (val : m (sp + 80#64) = tag.toBitVec)
    (read : UserSpan p.readable (sp + 80) 1)
    (valid : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 6 ∨ tag = 7) :
    CheckedArrives p ⟨base + 151, r, f, m, fs⟩ (fun t =>
      t.pc = base + 167 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 5 = sp + 208 ∧ t.regs 3 = r 3 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    Btcd.RiscV.readByte, val]
  refine ⟨read, ?_⟩
  rcases valid with rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide)]
    exact ⟨(ex.2 167 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, bp,
      rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right (by decide)]
    exact ⟨(ex.2 167 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, bp,
      rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rw [ite_eq_left (by decide)]
    x86_block code
  · x86_block code
    exact ⟨(ex.2 167 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, bp,
      rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    exact ⟨(ex.2 167 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, bp,
      rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
