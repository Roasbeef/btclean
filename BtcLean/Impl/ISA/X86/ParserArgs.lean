import BtcLean.Impl.ISA.StackInput

/-!
  # The arguments of the btcd signature parser on x86-64

  ParseBaseSigAndPubkey and the two routines above it take the public key, the
  signature with its hash type, and the engine in the same registers.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The addresses and the capacities of the arguments. -/
structure Args where
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Word
  /-- The first byte of the signature. -/
  sig : Word
  /-- The capacity of the signature slice. -/
  sigCap : Word
  /-- The script engine. -/
  vm : Word

/-- The registers hold the arguments for slices of these lengths. -/
def Args.At (q : Args) (key sig : List UInt8) (r : Nat → Word) : Prop :=
  r 0 = q.key ∧ r 3 = word key.length ∧ r 1 = q.keyCap ∧ r 7 = q.sig ∧ r 6 = word sig.length ∧
    r 8 = q.sigCap ∧ r 9 = q.vm

end BtcLean.Impl.ISA.X86.SigParse
