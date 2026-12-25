import BtcLean.Impl.ISA.Heap

/-!
  # The text of a C++ exception

  A `std::runtime_error` has two words: the address of its method table and a
  pointer to its text. The text is a reference counted string of the C++
  library. A block holds the length, the capacity and the number of further
  references in 24 bytes, then the text with a zero byte.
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

end BtcLean.Impl.ISA.X86
