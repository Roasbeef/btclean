import BtcLean.Impl.ISA.X86.GoLayout

/-!
  # What btcd's wire writers write to on x86-64

  Every wire writer gets an io.Writer whose concrete value is a SHA-256 digest.
  Most of them also get a buffer of eight bytes for the integers.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The writer and the objects that a routine may write. -/
structure Port where
  /-- The method table of the writer. -/
  tab : Word
  /-- The digest behind the writer. -/
  digest : Word
  /-- The other objects, each with its size. -/
  owns : List (Word × Nat)

namespace Port

/-- The bytes that a routine with a frame at `sp` may write. -/
def area (w : Port) (L : Layout) (sp : Word) : List (Word × Nat) :=
  (w.digest, 120) :: (w.owns ++ L.area sp)

/-- The bytes that a routine may write as its caller at `sp` sees them. The
routine spills its arguments into `n` bytes. -/
def seen (w : Port) (sp : Word) (n : Nat) : List (Word × Nat) :=
  (w.digest, 120) :: (w.owns ++ [(sp, n)])

end Port

end BtcLean.Impl.ISA.X86.Wire
