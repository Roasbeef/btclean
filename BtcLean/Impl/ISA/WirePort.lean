import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.WireSink

/-!
  # What btcd's wire writers write to

  Every wire writer gets an io.Writer whose concrete value is a SHA-256 digest
  or a buffer. Most of them also get a buffer of eight bytes for the integers.
-/

namespace BtcLean.Impl.ISA.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The writer and the objects that a routine may write. -/
structure Port where
  /-- The method table of the writer. -/
  tab : Word
  /-- The object behind the writer. -/
  sink : Word
  /-- The other objects, each with its size. -/
  owns : List (Word × Nat)
  /-- The kind of the writer. -/
  kind : Sink

namespace Port

/-- The writer with the method table `tab` and the object `sink`, without other
objects. -/
abbrev bare (tab sink : Word) (kind : Sink := .digest) : Port := ⟨tab, sink, [], kind⟩

/-- The writer and a buffer of `n` bytes. -/
abbrev lent (tab sink b : Word) (n : Nat) (kind : Sink := .digest) : Port :=
  ⟨tab, sink, [(b, n)], kind⟩

/-- The bytes behind the writer: the digest, or the buffer and its slice. -/
def parts (w : Port) (m : Memory) : List (Word × Nat) :=
  match w.kind with
  | .digest => [(w.sink, 120)]
  | .buffer .. => [(w.sink, 40), (readLE m w.sink 8, (readLE m (w.sink + 16) 8).toNat)]

/-- The bytes that a routine may write as its caller at `sp` sees them. The
routine spills its arguments into `n` bytes. -/
def seen (w : Port) (m : Memory) (sp : Word) (n : Nat) : List (Word × Nat) :=
  w.parts m ++ (w.owns ++ [(sp, n)])

variable {w : Port}

/-- The ranges behind the writer depend only on the two words of the slice. -/
theorem parts_same {m heap : Memory} (base : readLE heap w.sink 8 = readLE m w.sink 8)
    (cap : readLE heap (w.sink + 16) 8 = readLE m (w.sink + 16) 8) : w.parts heap = w.parts m := by
  unfold parts
  rw [base, cap]

end Port

end BtcLean.Impl.ISA.Wire
