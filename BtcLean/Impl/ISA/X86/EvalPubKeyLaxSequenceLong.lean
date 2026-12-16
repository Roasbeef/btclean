import BtcLean.Impl.ISA.X86.EvalPubKeyLaxInteger

/-!
  # The outer lax DER length

  The ignored sequence length has a one-byte or extended encoding.
  Only the number of skipped bytes enters the cursor.

  Checked claims:
  * The checked extended form rejects missing length bytes and
    leaves the first INTEGER cursor after the complete field.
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

open BtcLean.Secp256k1
variable {tag : UInt8} {q : Nat → Word} {t : State}

/-- The outer skip either fails directly or positions the first
INTEGER at the beginning of the unconsumed suffix. -/
def SequenceAt (base data : Word) (r : Nat → Word) (m : Memory)
    (total : Nat) (parsed : Option (List UInt8)) (t : State) : Prop :=
  match parsed with
  | none => LaxFailure base r t
  | some rest =>
    t.pc = base + 131 ∧ LaxSaved r t.regs ∧ t.regs 3 = word total ∧
    ∃ pos, t.regs 2 = word pos ∧ LaxSuffix m data total pos rest

/-- The original caller remains available through adjacent header checks. -/
theorem LaxSaved.trans {u : Nat → Word} (one : LaxSaved r q) (two : LaxSaved q u) :
    LaxSaved r u := by
  obtain ⟨a, b, c, d, e, f⟩ := one
  obtain ⟨x, y, z, k, l, n⟩ := two
  exact ⟨x.trans a, y.trans b, z.trans c, k.trans d, l.trans e, n.trans f⟩

/-- The sequence branch preserves the original caller across a prior test. -/
theorem SequenceAt.before {result : Option (List UInt8)}
    (h : SequenceAt base data q m total result t) (held : LaxSaved r q) :
    SequenceAt base data r m total result t := by
  cases result with
  | none => exact LaxFailure.before h held
  | some rest =>
    obtain ⟨pc, kept, n, pos⟩ := h
    exact ⟨pc, held.trans kept, n, pos⟩

/-- The extended SEQUENCE length skips the stated number of bytes,
even zero. It never uses their value to bound the two integers. -/
theorem sequenceLong (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word total) (zero : r 0 = 0)
    (count : r 1 = word tag.toNat) (long : 128 ≤ tag.toNat)
    (h : LaxSuffix m data total 2 a) :
    CheckedArrives p ⟨base + 456, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      SequenceAt base data r m total (Der.skipSequenceLength (tag :: a)) t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have diff {u v : Nat} (le : v ≤ u) : word u + -word v = word (u - v) := by
    rw [← BitVec.sub_eq_add_neg, Tokenizer.word_sub le]
  have b := h.bound
  have size := h.size
  have lt := tag.toNat_lt
  x86_block code
  simp only [len, count, zeroAdd, BitVec.reduceAdd, Der.skipSequenceLength, ite_eq_right
    (not_lt.mpr long)]
  rw [show word total + -2 = word (total - 2) from diff (v := 2) (by omega),
    show word tag.toNat + -128 = word (tag.toNat - 128) from diff long]
  by_cases fits : tag.toNat - 128 ≤ a.length
  · rw [ite_eq_right (by simp [word]; omega)]
    x86_block code
    simp only [count, zeroAdd, ite_eq_left fits]
    refine ⟨(ex.2 131 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, len, _, ?_, (h.split fits).2⟩
    change word tag.toNat + -word 126 = _
    rw [diff (by omega)]
    exact congrArg word (by omega)
  rw [ite_eq_left (by simp [word]; omega)]
  simp only [ite_eq_right fits]
  exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, zero,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
