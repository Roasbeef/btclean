import BtcLean.Impl.ISA.RV64.SeparatorOwned

/-!
  # The output buffer of RV64 removeOpcodeRaw

  The output pointer is nil until the loop finds the first separator. From
  then on it addresses a new buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- The output pointer is nil before the first separator. After it, the
pointer addresses a fresh buffer that starts with the output. -/
structure Output (p : Permissions) (H : GoHeap) (old : Memory) (buf : Word) (size : Nat)
    (out : List UInt8) (changed : Bool) (m : Memory) : Prop where
  /-- The pointer is set exactly after the first separator. -/
  mode : buf ≠ 0 ↔ changed = true
  /-- The buffer can be read. -/
  read : changed = true → Span p.readable buf size
  /-- The buffer can be written. -/
  write : changed = true → Span p.writable buf size
  /-- The buffer was free at the entry. -/
  fresh : changed = true → ∀ i, i < size → ¬H.live old (buf + BitVec.ofNat 64 i)
  /-- The buffer is in use now. -/
  live : changed = true → ∀ i, i < size → H.live m (buf + BitVec.ofNat 64 i)
  /-- Only the buffer was taken. -/
  grown : H.Grown (if changed then H.charge size else 0) old m
  /-- The buffer starts with the output. -/
  stored : changed = true → Stored buf out m

end BtcLean.Impl.ISA.RV64.Separators
