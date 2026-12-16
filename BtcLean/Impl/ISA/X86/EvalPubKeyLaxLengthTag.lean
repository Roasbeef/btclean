import BtcLean.Impl.ISA.X86.EvalPubKeyLaxTag
import BtcLean.Impl.ISA.X86.EvalPubKeyShortHeader

/-!
  # Reading an INTEGER length byte

  The offset points to the already measured tag. A separate bound
  check precedes each length-byte load.

  Checked claims:
  * The high bit selects the short or extended length path.
    A missing length byte reaches the zero-result epilogue.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

variable {tag : UInt8}

/-- The signed test of a byte at least 128 selects a long form. -/
theorem longSigned (long : 128 ≤ tag.toNat) :
    decide (((((word tag.toNat).truncate 8).signExtend 64).truncate 32).toInt < 0) = true := by
  have all : ∀ x : BitVec 8, 128 ≤ x.toNat →
      decide (((((word x.toNat).truncate 8).signExtend 64).truncate 32).toInt < 0) = true :=
    by decide +kernel
  exact all tag.toBitVec long

/-- A tag at the final byte lacks a length and the parser returns zero. -/
theorem lengthMissing (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (zero : r 0 = 0) (endAt : r (scanCount first) + 1 = r 3) :
    CheckedArrives p ⟨base + tagNext first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LaxFailure base r t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [tagNext, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code <;> simp only [zeroAdd, BitVec.reduceAdd] <;>
    erw [endAt, ite_eq_left (by simp)] <;>
    exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, zero,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Loading the actual length byte advances both cursors past
the header and selects the corresponding signed test. -/
theorem lengthPresent (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanCount first) = word off)
    (h : LaxSuffix m data total (off + 1) (tag :: a)) :
    CheckedArrives p ⟨base + tagNext first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      t.pc = base + (if tag.toNat < 128 then lengthCheck first else longStart first) ∧
      t.regs 0 = r 0 ∧ t.regs (scanStart first) = word (off + 2) ∧
      t.regs (scanCount first) = word tag.toNat ∧ LengthSaved first r t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have diff : ¬(word total == word (off + 1)) = true := by rw [BEq.comm]; exact h.more
  have add : word off + 1 = word (off + 1) := (BitVec.ofNat_add off 1).symm
  cases first <;>
    simp only [tagNext, lengthCheck, longStart, scanStart, scanCount, Bool.false_eq_true,
      ↓reduceIte] at * <;> x86_block code
  all_goals
    simp only [len, start, BitVec.reduceAdd, zeroAdd]
    erw [add, ite_eq_right diff]
    x86_block code
    simp only [src, start, zeroAdd, BitVec.reduceAdd]
    erw [add]
    refine ⟨h.access read, ?_⟩
    rw [h.field.initialByte]
    by_cases small : tag.toNat < 128
    · rw [ite_eq_right (shortSigned small)]
      simp only [ite_eq_left small]
      exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
        (BitVec.ofNat_add off 2).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put]⟩
    rw [ite_eq_left (longSigned (tag := tag) (by omega))]
    simp only [ite_eq_right small]
    exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      (BitVec.ofNat_add off 2).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put]⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
