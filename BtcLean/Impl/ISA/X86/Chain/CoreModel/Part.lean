/-!
  # The type `Part`

  This type belongs to `Library.lean`:
  one library with all outside functions of Core's block validation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

/-- The contracts. -/
inductive Part where
  /-- `memcpy`, `memmove` and `memset`. -/
  | bytes
  /-- `memcmp`. -/
  | compare
  /-- The allocator, with `memmove`. -/
  | heap
  /-- `strlen`. -/
  | text
  /-- The tree functions. -/
  | tree
  /-- The hash functions. -/
  | sha
  /-- The double hash of pairs. -/
  | pairs
  /-- The functions that make a message. -/
  | makers
  /-- The clock. -/
  | clock
  /-- `tinyformat::format<int>`. -/
  | format
  /-- The growth policy of a hash table. -/
  | growth
  /-- The string streams. -/
  | streams
  deriving DecidableEq

end BtcLean.Impl.ISA.X86.Chain.CoreModel
