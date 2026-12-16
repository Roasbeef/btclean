import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLongStart

/-!
  # A bounded long-form length

  The checked first load supplies the count of encoded length
  bytes. Zero padding may exhaust all of them.

  Checked claims:
  * Every accepted long length selects the independent payload,
    including an empty length field and either kind of failure.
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

variable {n : Nat} {t : State}

/-- A zero-byte length has no leading-zero loop. All positive
widths visit the measured scan, including all-zero encodings. -/
theorem trimmedLength (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word n)
    (field : FieldAt m (data + word off) (shortContent a z))
    (fit : off + n ≤ total) (bound : total ≤ 520)
    (eq : n = z + a.length) (small : n ≤ 127) (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + (if n = 0 then lengthZero first else lengthTest first), r, f,
      m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LengthResult first base r (off + z) total a t) := by
  by_cases empty : n = 0
  · obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : z = 0 := by omega
    subst n
    simpa [LengthResult, natOfBytes, show off ≤ total by omega] using
      lengthEmpty (f := f) (fs := fs) code ex start
  rw [ite_eq_right empty]
  subst n
  exact lengthParsed code ex src len read start count field (by omega) bound
    (by omega) small head

/-- The measured suffix assigns the independent INTEGER result
even when its length bytes are too wide or its payload is truncated. -/
theorem LaxSuffix.parsed (h : LaxSuffix m data total off body) (fit : n ≤ body.length)
    (eq : n = z + a.length) (drop : (body.take n).dropWhile (· == 0) = a)
    (step : LengthResult first base r (off + z) total a t) :
    IntegerAt first base data r m total
      (if ((body.take n).dropWhile (· == 0)).length < 4 then
        if natOfBytes ((body.take n).dropWhile (· == 0)) ≤ (body.drop n).length then
          some ((body.drop n).take (natOfBytes ((body.take n).dropWhile (· == 0))),
            (body.drop n).drop (natOfBytes ((body.take n).dropWhile (· == 0))))
        else none
      else none) t := by
  rw [drop]
  unfold LengthResult at step
  by_cases small : a.length < 4
  · rw [ite_eq_left small]
    apply (h.split fit).2.result
    rw [Nat.add_assoc off z, ← eq] at step
    simpa [small] using step
  rw [ite_eq_right small]
  rw [ite_eq_right (fun ok => small ok.1)] at step
  exact step

end BtcLean.Impl.ISA.X86.Eval.PubKey
