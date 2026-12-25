import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.Ranges

/-!
  # The text of a C++ exception

  A `std::runtime_error` has two words: the address of its method table and a
  pointer to its text. The text is a reference counted string of the C++
  library. A block holds the length, the capacity and the number of further
  references in 24 bytes, then the text with a zero byte.

  Checked claims:
  * The text belongs to the object as long as nobody writes to the pointer
    or to the block.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The block at `rep` holds a text of `n` bytes that nobody else uses, and
the word at `obj + 8` points to the text. -/
structure ErrorText {ok : Word → Prop} (H : Heap ok) (m : Memory) (obj rep : Word) (n : Nat) :
    Prop where
  /-- The block of the text. -/
  live : H.block m rep (n + 25)
  /-- The object points behind the three numbers. -/
  link : readLE m (obj + 8#64) 8 = rep + 24#64
  /-- The capacity of the block. -/
  room : readLE m (rep + 8#64) 8 = word n
  /-- There is no further reference. -/
  single : readLE m (rep + 16#64) 4 = 0

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {obj rep : Word} {n : Nat}
  {rs : List (Word × Nat)}

/-- Changes elsewhere keep the text. -/
theorem ErrorText.keeps (h : ErrorText H m obj rep n) (keep : H.Keeps rs m heap)
    (live : H.block heap rep (n + 25)) (own : H.Owned m (obj + 8#64) 8)
    (gap : ∀ r ∈ rs, Apart r (obj + 8#64, 8)) (away : ∀ r ∈ rs, Apart r (rep, n + 25)) :
    ErrorText H heap obj rep n := by
  have mine := Heap.block_owned h.live
  have clear : Clear rs rep (n + 25) := Clear.apart (r := (rep, n + 25)) away
  exact ⟨live, (keep.read own (Clear.apart (r := (obj + 8#64, 8)) gap)).trans h.link,
    (keep.read (mine.field 8 8 (by omega)) (clear.field 8 8 (by omega))).trans h.room,
    (keep.read (mine.field 16 4 (by omega)) (clear.field 16 4 (by omega))).trans h.single⟩

end BtcLean.Impl.ISA.X86
