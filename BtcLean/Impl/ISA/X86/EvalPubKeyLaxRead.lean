import BtcLean.Impl.ISA.X86.EvalPubKeyLaxTrimmed

/-!
  # The measured INTEGER length

  Use the signed test on the length byte to connect the short and
  long branches to the independent INTEGER parser.

  Checked claims:
  * Both lengths select the original payload. A malformed length
    returns zero with the same caller.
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
variable {tag : UInt8}

/-- The checked extended length follows all supplied count bytes
or fails at the corresponding bound. Leading zeros do not affect
the accumulated value. -/
theorem longRead (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word tag.toNat)
    (zero : r 0 = 0) (suffix : LaxSuffix m data total off a) (long : 128 ≤ tag.toNat) :
    CheckedArrives p ⟨base + longStart first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      IntegerAt first base data r m total (Der.readInteger (2 :: tag :: a)) t) := by
  let n := tag.toNat - 128
  have size := suffix.size
  have lt := tag.toNat_lt
  have measured : r (scanCount first) = word (128 + n) :=
    count.trans (congrArg word (Nat.add_sub_of_le long).symm)
  obtain ⟨ok, i, stage, mem, thread, test⟩ :=
    longStartChecked (f := f) (fs := fs) code ex len zero start measured
      (by omega) suffix.bound (by unfold n; omega)
  simp only [Der.readInteger, ↓reduceIte, Der.readIntegerLength, ite_eq_right (not_lt.mpr long)]
  by_cases fit : n ≤ a.length
  · rw [ite_eq_left (by omega)] at test
    obtain ⟨pc, pos, width, keep⟩ := test
    obtain ⟨xs, z, field, head, drop⟩ := splitLaxDigits (a.take n)
    have eq : n = z + xs.length := by
      have given := List.length_take_of_le fit
      rw [field, shortContent, List.length_append, List.length_replicate] at given
      exact given.symm
    have bytes := (suffix.split fit).1
    rw [field] at bytes
    obtain ⟨_, t, next, same, fs', result⟩ :=
      trimmedLength (f := i.flags) (fs := fs) code ex (keep.2.2.1.trans src)
        (keep.1.trans len) read pos width bytes (by omega) suffix.bound eq (by unfold n; omega) head
    rw [← pc, ← mem, ← thread] at next
    refine ⟨ok, t, stage.trans next, same, fs', ?_⟩
    have done := suffix.parsed fit eq drop (result.before keep)
    by_cases few : xs.length < 4 <;> simpa [fit, drop, few, n] using done
  rw [ite_eq_right (by omega)] at test
  unfold n at fit
  simp only [ite_eq_right fit]
  exact ⟨ok, i, stage, mem, thread, test⟩

/-- A short length uses the original checked remaining-span
comparison and no length-digit loop. -/
theorem shortRead (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word tag.toNat)
    (suffix : LaxSuffix m data total off a) (small : tag.toNat < 128) :
    CheckedArrives p ⟨base + lengthCheck first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      IntegerAt first base data r m total (Der.readInteger (2 :: tag :: a)) t) := by
  obtain ⟨ok, t, trace, same, thread, result⟩ :=
    lengthBound (f := f) (fs := fs) code ex len start count (by rw [← suffix.size]; omega)
      suffix.bound (by omega)
  refine ⟨ok, t, trace, same, thread, ?_⟩
  simp only [Der.readInteger, ↓reduceIte, Der.readIntegerLength, ite_eq_left small]
  exact suffix.result result

end BtcLean.Impl.ISA.X86.Eval.PubKey
