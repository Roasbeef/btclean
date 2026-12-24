import BtcLean.Impl.ISA.GoSource

/-!
  # The stack items of btcd's opcodeCheckMultiSig

  The opcode takes its counts, its keys, its signatures and one extra item off
  the main stack. Each item is a Go slice, and nothing writes its bytes.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A readable input of the opcode. -/
def Seen (p : Permissions) (I : Word → Prop) (x : Word) : Prop := p.readable x ∧ I x

/-- One item of the stack with the pointer and the capacity of its slice. -/
structure Item where
  /-- The first byte. -/
  ptr : Word
  /-- The capacity of the slice. -/
  cap : Nat
  /-- The contents. -/
  bytes : List UInt8

/-- The bytes of the item are inputs. The item is within the element limit, and
its capacity is a valid Go slice capacity. -/
def Item.At (x : Item) (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Span (Seen p I) x.ptr x.bytes.length ∧
    (∀ i (h : i < x.bytes.length), start (x.ptr + word i) = x.bytes[i].toBitVec) ∧
    x.bytes.length ≤ 520 ∧ x.bytes.length ≤ x.cap ∧ x.cap < 2 ^ 63

end BtcLean.Impl.ISA.Multisig
