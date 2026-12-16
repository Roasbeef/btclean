import BtcLean.Impl.ISA.X86.EvalPubKeyLaxSuffix

/-!
  # The checked long-form length span

  The selected length byte encodes the number of following length
  bytes. The checked branches compare that count with the suffix.

  Checked claims:
  * Each INTEGER rejects a truncated length field and handles the
    zero count separately from the first measured byte scan.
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

/-- The two high-bit tests enter their own long-form branches. -/
def longStart (first : Bool) : Word := if first then 480 else 584

/-- The high-bit subtraction leaves the declared count if it
fits in the remaining bytes, otherwise the parser exits with zero. -/
theorem longStartChecked {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word total) (zero : r 0 = 0)
    (start : r (scanStart first) = word off)
    (count : r (scanCount first) = word (128 + n))
    (pos : off ≤ total) (bound : total ≤ 520) (small : n ≤ 127) :
    CheckedArrives p ⟨base + longStart first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      if off + n ≤ total then
        t.pc = base + (if n = 0 then lengthZero first else lengthTest first) ∧
        t.regs (scanStart first) = word off ∧ t.regs (scanCount first) = word n ∧
        LengthSaved first r t.regs
      else LaxFailure base r t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have sub : word (128 + n) + -128 = word n := by
    change word (128 + n) + -word 128 = _
    rw [← BitVec.sub_eq_add_neg, Tokenizer.word_sub (by omega), Nat.add_sub_cancel_left]
  have lt : (word (total - off)).toNat < (word n).toNat ↔ ¬off + n ≤ total := by
    simp [word]
    omega
  cases first <;>
    simp only [longStart, scanStart, scanCount, lengthZero, lengthTest,
      Bool.false_eq_true, ↓reduceIte] at * <;> x86_block code
  all_goals
    simp only [len, start, count, Tokenizer.word_sub pos, sub]
    by_cases fit : off + n ≤ total
    case neg =>
      rw [ite_eq_left (by simpa using lt.mpr fit)]
      simp only [ite_eq_right fit]
      exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, zero, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by simpa using mt lt.mp (not_not.mpr fit))]
    simp only [ite_eq_left fit]
    x86_block code
    by_cases empty : n = 0
    · subst n
      rw [ite_eq_right (by decide)]
      x86_block code
      exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, start, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put]⟩
    have ne : word n ≠ 0 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word] at this
      omega
    rw [ite_eq_left (by simpa using ne)]
    simp only [ite_eq_right empty]
    exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, start, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put]⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
