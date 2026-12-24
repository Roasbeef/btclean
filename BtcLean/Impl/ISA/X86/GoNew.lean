import BtcLean.Impl.ISA.GoOwned

/-!
  # A Go object that a routine hands out on x86-64

  A routine may return a buffer that nobody used when it started. Its caller
  owns this buffer from then on.

  Checked claims:
  * The caller of the routine owns the new object.
  * A new object is not nil.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object of `n` bytes at `o` was taken into use between two memories. -/
structure New (p : Permissions) (H : GoHeap) (o : Word) (n : Nat) (m heap : Memory) : Prop where
  /-- It can be read. -/
  read : Span p.readable o n
  /-- It can be written. -/
  write : Span p.writable o n
  /-- It was free. -/
  free : ∀ i, i < n → ¬H.live m (o + word i)
  /-- It is now in use. -/
  live : ∀ i, i < n → H.live heap (o + word i)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g o : Word} {n cost : Nat}
  {I : Word → Prop} {start m heap out : Memory}

/-- The routine owns the new object. -/
theorem New.owned (h : New p H o n m heap) (f : GoFrame p H a g I start m) :
    GoOwned p H a I o n heap := .fresh f h.read h.write h.free h.live

/-- An object of the routine that was free at the start. -/
theorem New.of_owned (own : GoOwned p H a I o n heap) (free : ∀ i, i < n → ¬H.live m (o + word i)) :
    New p H o n m heap :=
  ⟨own.read, own.write, free, fun i hi => (own.safe.2 i hi).live⟩

/-- The object stays in use. -/
theorem New.after (h : New p H o n m heap) (grown : H.Grown cost heap out) : New p H o n m out :=
  { h with live := fun i hi => grown.live _ (h.live i hi) }

/-- The object was already free before some earlier steps. -/
theorem New.before (h : New p H o n m heap) (grown : H.Grown cost start m) :
    New p H o n start heap :=
  { h with free := fun i hi was => h.free i hi (grown.live _ was) }

/-- The nil address is always in use, so it is no new object. -/
theorem New.ne_nil (h : New p H o n m heap) (some : 0 < n) : o ≠ 0 := by
  rintro rfl
  exact h.free 0 some (by simpa [word] using H.nil m)

end BtcLean.Impl.ISA.X86
