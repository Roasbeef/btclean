import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthBound

/-!
  # The length check after accumulation

  The two accumulation loops reach separate comparisons through
  unconditional jumps. The empty branches bypass both comparisons.

  Checked claims:
  * A completed length is checked against the remaining input.
    An all-zero length produces an empty payload.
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

variable {q : Nat → Word} {t : State} {n : Nat}

/-- The decoder keeps the caller slots even when a length is out of range. -/
theorem LengthSaved.caller (h : LengthSaved first r q) : LaxSaved r q :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- A length failure reports the same original caller after the earlier steps. -/
theorem LaxFailure.before (h : LaxFailure base q t) (pre : LaxSaved r q) :
    LaxFailure base r t := by
  obtain ⟨pc, value, a, b, c, d, e, f⟩ := h
  obtain ⟨u, v, w, x, y, z⟩ := pre
  exact ⟨pc, value, a.trans u, b.trans v, c.trans w, d.trans x, e.trans y, f.trans z⟩

/-- A successful length retains the original caller and earlier field. -/
theorem ContentAt.before (h : ContentAt first base q off n t) (pre : LengthSaved first r q) :
    ContentAt first base r off n t := by
  obtain ⟨pc, ⟨a, b, c, d, e, f⟩, start, count, left, right⟩ := h
  obtain ⟨u, v, w, x, y, z⟩ := pre.caller
  refine ⟨pc, ⟨a.trans u, b.trans v, c.trans w, d.trans x, e.trans y, f.trans z⟩,
    start, count, fun side => ⟨(left side).1.trans pre.1, (left side).2⟩, ?_⟩
  intro side
  obtain ⟨_, _, _, _, _, _, _, kept⟩ := pre
  exact ⟨(right side).1.trans (kept side).1, (right side).2.trans (kept side).2⟩

/-- A zero decoded length reaches the next header or the scan
without reading the absent payload. -/
theorem lengthEmpty (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (start : r (scanStart first) = word off) :
    CheckedArrives p ⟨base + lengthZero first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ ContentAt first base r off 0 t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [lengthZero, scanStart, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  · exact ⟨(ex.2 271 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, start, rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
  exact ⟨(ex.2 204 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, start, rfl, fun _ => ⟨rfl, start⟩, by simp⟩

/-- After the last accumulation step each jump reaches the measured
payload bound check with the same offset and count. -/
theorem lengthFinish (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word total) (start : r (scanStart first) = word off)
    (count : r (scanCount first) = word n) (pos : off ≤ total)
    (bound : total ≤ 520) (small : n < 2 ^ 64) :
    CheckedArrives p ⟨base + lengthDone first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      if off + n ≤ total then ContentAt first base r off n t else LaxFailure base r t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have check := lengthBound (f := f) (fs := fs) code ex len start count pos bound small
  cases first <;>
    simp only [lengthDone, Bool.false_eq_true, ↓reduceIte] <;>
    x86_block code <;> exact check

end BtcLean.Impl.ISA.X86.Eval.PubKey
