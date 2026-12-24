import BtcLean.Impl.ISA.RV64.VerifyScriptStored

/-!
  # Script code that may live in a second buffer

  A deletion replaces a long script code by a shorter one in a new buffer.
  The caller's object then names that buffer. This form of the storage
  predicate takes the buffer as a parameter.

  Checked claims:
  * StoredCode is the instance for the buffer of the original copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)

set_option maxRecDepth 65536

variable {buffer : Word} {code : List UInt8} {m : Memory} {n : Nat}

/-- The first byte of the script code, given its buffer and its size. -/
def heldData (buffer : Word) (n : Nat) : Word := if n ≤ 28 then codeObject else buffer

/-- The caller's object holds the script code inline or in this buffer. -/
structure HeldCode (buffer : Word) (code : List UInt8) (m : Memory) : Prop where
  /-- The interpreter's length limit applies to the script code. -/
  bound : code.length ≤ 10000
  /-- The helper runs with the base signature version. -/
  version : readLE m (checkFrame + 20) 4 = 0
  /-- The tagged size selects inline or external storage. -/
  count : readLE m (codeObject + 28) 4 = word (codeCount code.length)
  /-- A long script code is reached through the object's pointer. -/
  pointer : 28 < code.length → readLE m codeObject 8 = buffer
  /-- The selected storage contains the complete script code. -/
  bytes : Core.ScriptRange m (heldData buffer code.length)
    (heldData buffer code.length + word code.length) code

/-- The original copy keeps its first buffer. -/
theorem StoredCode.held (h : StoredCode code m) : HeldCode codeBuffer code m :=
  ⟨h.bound, h.version, h.count, h.pointer, h.bytes⟩

/-- A script code in the first buffer has the original form. -/
theorem HeldCode.stored (h : HeldCode codeBuffer code m) : StoredCode code m :=
  ⟨h.bound, h.version, h.count, h.pointer, h.bytes⟩

/-- Both forms agree with the prevector representation used by Core. -/
theorem HeldCode.storage (h : HeldCode buffer code m) :
    Core.Storage m codeObject (heldData buffer code.length) code.length := by
  have count := h.count
  unfold codeCount at count
  unfold heldData
  by_cases small : code.length ≤ 28
  · rw [ite_eq_left small] at count ⊢
    exact .inl ⟨count, small, rfl⟩
  rw [ite_eq_right small] at count ⊢
  exact .inr ⟨count, h.pointer (by omega)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
