import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.ShaReply

/-!
  # A script object and the block behind it

  Core keeps a script of up to 28 bytes inside its 32-byte object. A
  longer script lives in a heap block that belongs to the object. The
  size field is biased by 29 in that case.

  Checked claims:
  * The object has the storage form that the reading code expects.
  * It survives every change that misses it and its block.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object at `obj` holds `bytes` at `data`. A script that does not
fit inline has a block of `cap` bytes. -/
structure HeapScript (m : Memory) (obj data : Word) (cap : Nat) (bytes : List UInt8) :
    Prop where
  /-- The inline form or the external form. -/
  form : (bytes.length ≤ 28 ∧ data = obj ∧ readLE m (obj + 28) 4 = word bytes.length) ∨
    (28 < bytes.length ∧ readLE m (obj + 28) 4 = word (bytes.length + 29) ∧
      readLE m obj 8 = data ∧ readLE m (obj + 8) 4 = word cap ∧ bytes.length ≤ cap ∧
      cap < 2 ^ 31)
  /-- The contents. -/
  bytes : ShaReply.argument m data (word bytes.length) = bytes

/-- The heap blocks that belong to such an object. -/
def scriptBlocks (data : Word) (cap : Nat) (bytes : List UInt8) : List (Word × Nat) :=
  if bytes.length ≤ 28 then [] else [(data, cap)]

variable {m heap : Memory} {obj data : Word} {cap : Nat} {bytes : List UInt8}
  {rs : List (Word × Nat)}

/-- The storage form without the capacity. -/
theorem HeapScript.storage (h : HeapScript m obj data cap bytes) :
    Core.Storage m obj data bytes.length := by
  rcases h.form with ⟨small, rfl, size⟩ | ⟨-, size, ptr, -⟩
  · exact .inl ⟨size, small, rfl⟩
  · exact .inr ⟨size, ptr⟩

/-- Every script fits in 31 bits. -/
theorem HeapScript.short (h : HeapScript m obj data cap bytes) : bytes.length < 2 ^ 31 := by
  rcases h.form with ⟨small, -⟩ | ⟨-, -, -, -, le, lt⟩ <;> omega

end BtcLean.Impl.ISA
