import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # Reading a pair of short-form DER integers on x86-64

  The compact initializer preserves the input pointer and length.
  The next instructions read the short-form headers of the supplied input.

  Checked claims:
  * The sequence and integer lengths select the encoded field sizes.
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

/-- Loading a short length as a signed byte gives the nonnegative
length used by the parser's subsequent bound check. -/
theorem shortSigned {n : Nat} (bound : n < 128) :
    ¬decide (((((word n).truncate 8).signExtend 64).truncate 32).toInt < 0) = true := by
  have byte : ∀ b : BitVec 8, b.toNat < 128 →
      ¬decide (((b.signExtend 64).truncate 32).toInt < 0) = true := by decide +kernel
  apply byte
  simp [word]
  omega

private theorem differs {n : Nat} {x : Word} (bound : n < 2 ^ 64) (smaller : x.toNat < n) :
    ¬(word n == x) = true := by
  intro eq
  have := congrArg BitVec.toNat (beq_iff_eq.mp eq)
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at this
  omega

/-- The checked sequence and first INTEGER header leave the declared first
count and an offset of four bytes into the original signature. -/
theorem shortSequence (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (fit : 4 + a + b < 128)
    (len : r 3 = word (6 + a + b)) (src : r 5 = data) (read : UserSpan p.readable data (6 + a + b))
    (tag : readLE m data 1 = 48)
    (body : readLE m (data + 1) 1 = word (4 + a + b))
    (first : readLE m (data + 2) 1 = 2) (rlen : readLE m (data + 3) 1 = word a) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.pc = base + 183 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = 0 ∧ t.regs 1 = 4 ∧ t.regs 2 = word a ∧ t.regs 3 = word (6 + a + b) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [len]
  rw [ite_eq_right (differs (by omega) (by simp))]
  x86_block code
  simp only [src, zeroAdd, addZero]
  refine ⟨by simpa using read.field 0 1 (by omega), ?_⟩
  rw [tag, ite_eq_right (by decide)]
  x86_block code
  simp only [len]
  rw [ite_eq_right (differs (by omega) (by simp; omega))]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by simp; omega), ?_⟩
  rw [body, ite_eq_right (shortSigned fit)]
  x86_block code
  simp only [len, BitVec.reduceAdd]
  rw [BEq.comm, ite_eq_right (differs (by omega) (by simp; omega))]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by simp; omega), ?_⟩
  erw [first, ite_eq_right (by decide)]
  x86_block code
  simp only [len, BitVec.reduceAdd, zeroAdd]
  rw [ite_eq_right (differs (by omega) (by simp; omega))]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by simp; omega), ?_⟩
  erw [rlen, ite_eq_right (shortSigned (by omega))]
  exact ⟨(ex.2 183 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, len, rfl, src, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
