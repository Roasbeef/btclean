import BtcLean.Impl.ISA.X86.EvalPubKeyShortHeader

/-!
  # Bounding the second DER integer on x86-64

  The parser uses the length of the first integer to find the
  second INTEGER header inside the signature.

  Checked claims:
  * Both lengths fit the original input.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {a b : Nat}

/-- Reading the second INTEGER header finds the second payload and its size. -/
theorem shortSecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (fit : 4 + a + b < 128)
    (len : r 3 = word (6 + a + b)) (src : r 5 = data) (read : UserSpan p.readable data (6 + a + b))
    (start : r 1 = 4) (count : r 2 = word a)
    (second : readLE m (data + word (4 + a)) 1 = 2)
    (slen : readLE m (data + word (5 + a)) 1 = word b) :
    CheckedArrives p ⟨base + 183, r, f, m, fs⟩ (fun t =>
      t.pc = base + 271 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = 0 ∧ t.regs 1 = 4 ∧ t.regs 2 = word a ∧ t.regs 3 = word b ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = word b ∧ t.regs 7 = word (6 + a) ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have four : word a + 4 = word (4 + a) := by
    rw [BitVec.add_comm]
    exact (BitVec.ofNat_add 4 a).symm
  have five : word (4 + a) + 1 = word (5 + a) := by
    rw [show 5 + a = (4 + a) + 1 by omega]
    exact (BitVec.ofNat_add (4 + a) 1).symm
  have six : word (4 + a) + 2 = word (6 + a) := by
    rw [show 6 + a = (4 + a) + 2 by omega]
    exact (BitVec.ofNat_add (4 + a) 2).symm
  x86_block code
  simp only [len, start, count, BitVec.reduceAdd]
  rw [ite_eq_right (by
    rw [show (4 : Word) = word 4 from rfl, Tokenizer.word_sub (by omega)]
    simp [word]
    omega)]
  x86_block code
  simp only [len, start, count, BitVec.reduceAdd, zeroAdd, addZero]
  rw [four, ite_eq_right (by
    intro h
    have := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp [word] at this
    omega)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by simp [word]; omega), ?_⟩
  erw [second, ite_eq_right (by decide)]
  x86_block code
  simp only [len, BitVec.reduceAdd, zeroAdd]
  rw [five, ite_eq_right (by
    intro h
    have := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp [word] at this
    omega)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by simp [word]; omega), ?_⟩
  erw [five, slen, ite_eq_right (shortSigned (by omega))]
  x86_block code
  simp only [len, BitVec.reduceAdd]
  rw [six, Tokenizer.word_sub (by omega), Nat.add_sub_cancel_left, ite_eq_right (by simp)]
  exact ⟨(ex.2 271 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, start, count, rfl, rfl, src, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
