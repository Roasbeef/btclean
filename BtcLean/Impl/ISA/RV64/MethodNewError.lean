import BtcLean.Impl.ISA.Spend.Box
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.RV64.MethodStage

/-!
  # The error that a stack method returns on RV64

  The methods return a new script error for a stack that is too short.

  Checked claims:
  * The error is not nil.
  * An error that is new at some point is new since the entry of the routine.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A script error in an object that was allocated between two memories. The
error consists of a code and a message. -/
structure NewError (p : Permissions) (H : GoHeap) (value code ptr len : Word) (m heap : Memory) :
    Prop where
  /-- The object is aligned and can be read. -/
  read : value.toNat % 8 = 0 ∧ Span p.readable value 24
  /-- It was free. -/
  free : ∀ i, i < 24 → ¬H.live m (value + word i)
  /-- It is now in use. -/
  live : ∀ i, i < 24 → H.live heap (value + word i)
  /-- It holds the error. -/
  error : ErrorAt heap value code ptr len

/-- The two words of an error interface name a new script error. Its code is
that of an invalid stack operation. -/
def StackFault (p : Permissions) (H : GoHeap) (table value : Word) (m heap : Memory) : Prop :=
  table = btcdRV64ErrorITabBase ∧ ∃ ptr len, NewError p H value (word 28) ptr len m heap

variable {p : Permissions} {H : GoHeap} {table value : Word} {cost : Nat}
  {start m heap : Memory}

/-- The error is not nil. -/
theorem StackFault.ne_nil (h : StackFault p H table value m heap) : table ≠ 0 := by
  rw [h.1]
  decide

/-- The error was already new before some earlier steps. -/
theorem StackFault.before (h : StackFault p H table value m heap)
    (grown : H.Grown cost start m) : StackFault p H table value start heap := by
  obtain ⟨eq, ptr, len, new⟩ := h
  exact ⟨eq, ptr, len, { new with free := fun i hi old => new.free i hi (grown.live _ old) }⟩

end BtcLean.Impl.ISA.RV64.Method
