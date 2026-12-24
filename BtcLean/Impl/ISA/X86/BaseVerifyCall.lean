import BtcLean.Impl.ISA.SegwitFields
import BtcLean.Impl.ISA.X86.LegacyModes

/-!
  # The base verifier of btcd on x86-64

  OP_CHECKSIG builds one record with the engine, the signature, the public
  key, the script code and the hash type. This module names its fields.
-/

namespace BtcLean.Impl.ISA.X86.BaseVerify

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The addresses and the capacities in the record. -/
structure Call where
  /-- The script engine. -/
  vm : Word
  /-- The first byte of the signature. -/
  sig : Word
  /-- The first byte of the signature without its hash type. -/
  der : Word
  /-- The capacity of that slice. -/
  derCap : Word
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Word
  /-- The first byte of the script code. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat

/-- The fields of the record. -/
abbrev Call.fields (c : Call) (code sig key : List UInt8) (method : UInt8) : Fields :=
  [(0, 8, c.vm), (8, 8, c.sig), (16, 8, word sig.length), (32, 8, c.der),
    (40, 8, word sig.dropLast.length), (48, 8, c.derCap), (56, 8, c.key),
    (64, 8, word key.length), (72, 8, c.keyCap), (80, 8, c.src), (88, 8, word code.length),
    (96, 8, word c.cap), (104, 4, (Legacy.kindOf method).zeroExtend 64)]

end BtcLean.Impl.ISA.X86.BaseVerify
