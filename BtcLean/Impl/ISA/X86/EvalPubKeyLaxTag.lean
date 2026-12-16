import BtcLean.Impl.ISA.X86.EvalPubKeyLaxRead

/-!
  # The two INTEGER tags

  Both paths test for exhaustion before reading their own tag
  from the remaining signature.

  Checked claims:
  * Each absent or mismatched tag selects the failure epilogue.
    An actual tag of two reaches the corresponding length check.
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

/-- Each tag is tested at its corresponding cursor. -/
def tagTest (first : Bool) : Word := if first then 131 else 204

/-- A correct tag reaches the next length-byte guard. -/
def tagNext (first : Bool) : Word := if first then 153 else 226

/-- An absent tag returns through the parser failure branch
without a memory read at the end of the input. -/
theorem tagMissing (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (endAt : r (scanCount first) = r 3) :
    CheckedArrives p ⟨base + tagTest first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LaxFailure base r t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [tagTest, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code <;> rw [endAt, ite_eq_left (by simp)] <;>
    exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A byte unequal to the expected tag sets the checked inequality bit. -/
theorem tagDiff {tag expect : UInt8} (bad : tag ≠ expect) :
    (!(word tag.toNat <<< 56 == (expect.toBitVec.zeroExtend 64) <<< 56)) = true := by
  have keep (x : UInt8) : ((word x.toNat <<< 56).extractLsb' 56 8) = x.toBitVec := by
    have all : ∀ b : BitVec 8, ((word b.toNat <<< 56).extractLsb' 56 8) = b :=
      by decide +kernel
    exact all x.toBitVec
  have ze : (expect.toBitVec.zeroExtend 64) = word expect.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  rw [ze]
  rw [Bool.not_eq_eq_eq_not, Bool.not_true]
  apply beq_eq_false_iff_ne.mpr
  intro eq
  exact bad (UInt8.toBitVec_inj.mp ((keep tag).symm.trans
    ((congrArg (fun x : Word => x.extractLsb' 56 8) eq).trans (keep expect))))

/-- Reading the tag for either field reaches its length-byte
check precisely when the measured tag is two. -/
theorem tagPresent {tag : UInt8} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanCount first) = word off) (h : LaxSuffix m data total off (tag :: a)) :
    CheckedArrives p ⟨base + tagTest first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      if tag = 2 then t.pc = base + tagNext first ∧ t.regs = put r 0 0
      else LaxFailure base r t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have diff : ¬(word total == word off) = true := by rw [BEq.comm]; exact h.more
  cases first <;>
    simp only [tagTest, tagNext, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code <;> simp only [len, start, ite_eq_right h.more, ite_eq_right diff] <;>
    x86_block code
  all_goals
    simp only [src, start, zeroAdd, addZero]
    refine ⟨h.access read, ?_⟩
    rw [h.field.initialByte]
    by_cases good : tag = 2
    · subst tag
      rw [ite_eq_right (by decide)]
      exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, by
        simp only [↓reduceIte]; exact ⟨rfl, rfl⟩⟩
    erw [ite_eq_left (tagDiff good)]
    simp only [ite_eq_right good]
    exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
