import BtcLean.Impl.ISA.Ranges

/-!
  # Reading one object after a store to another one

  Two objects do not overlap. A store to a field of the first object keeps
  every field of the second one.

  Checked claims:
  * `Apart.fields`: this holds for fields with offsets on both sides.
  * The other three rules leave out the offset zero.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {m : Memory} {a b v : Word} {w s k n : Nat}

/-- Both fields have an offset. -/
theorem Apart.fields (h : Apart (b, w) (a, s)) (i o : Word) (fit : i.toNat + k ≤ w)
    (fit' : o.toNat + n ≤ s) :
    readLE (storeLE k m (b + i) v) (a + o) n = readLE m (a + o) n :=
  ((h.mono (Part.at_ (s := (b, w)) i k fit)).mono_right
    (Part.at_ (s := (a, s)) o n fit')).reads.read_store m v

/-- The stored field is the first one. -/
theorem Apart.fieldsLeft (h : Apart (b, w) (a, s)) (o : Word) (fit : k ≤ w)
    (fit' : o.toNat + n ≤ s) : readLE (storeLE k m b v) (a + o) n = readLE m (a + o) n := by
  simpa using h.fields (m := m) (v := v) 0 o (by simpa using fit) fit'

/-- The field that is read is the first one. -/
theorem Apart.fieldsRight (h : Apart (b, w) (a, s)) (i : Word) (fit : i.toNat + k ≤ w)
    (fit' : n ≤ s) : readLE (storeLE k m (b + i) v) a n = readLE m a n := by
  simpa using h.fields (m := m) (v := v) i 0 fit (by simpa using fit')

/-- Both fields are the first ones. -/
theorem Apart.fieldsBoth (h : Apart (b, w) (a, s)) (fit : k ≤ w) (fit' : n ≤ s) :
    readLE (storeLE k m b v) a n = readLE m a n := by
  simpa using h.fields (m := m) (v := v) 0 0 (by simpa using fit) (by simpa using fit')

end BtcLean.Impl.ISA
