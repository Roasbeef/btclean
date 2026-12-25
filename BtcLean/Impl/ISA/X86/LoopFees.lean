/-!
  # What the library calls of the script loop on x86-64 may use

  The contracts of the library calls have seven bounds. The theorem about the loop
  holds for any values.
-/

namespace BtcLean.Impl.ISA.X86.Loop

/-- The bounds of the library calls. -/
structure Fees where
  /-- The stack of a call. -/
  stack : Nat
  /-- What a hash opcode takes from the heap for its hash function. -/
  hash : Nat
  /-- What a key parser or a signature parser takes from the heap. -/
  parse : Nat
  /-- What a call of the SHA-256 digest takes from the heap. -/
  sha : Nat
  /-- What the check of a signature takes from the heap. -/
  check : Nat
  /-- What errors.As takes from the heap. -/
  ask : Nat
  /-- What a wire writer and a call of its digest take from the heap in the
  script of a witness program. -/
  wire : Nat

end BtcLean.Impl.ISA.X86.Loop
