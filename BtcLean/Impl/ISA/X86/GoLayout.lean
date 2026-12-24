import BtcLean.Impl.ISA.StackArea

/-!
  # The layout of a Go frame on x86-64

  The prologue of a Go routine saves the frame pointer of its caller at the top
  of its frame. The return address follows, and then the slots where the
  routine may spill its register arguments.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The sizes of the two parts that a routine may write. -/
structure Layout where
  /-- The bytes from the stack pointer to the return address. They include the
  saved frame pointer. -/
  frame : Nat
  /-- The bytes of the argument slots above the return address. -/
  args : Nat

namespace Layout

/-- The bytes from the stack pointer to the end of the argument slots. -/
def top (L : Layout) : Nat := L.frame + 8 + L.args

/-- The bytes that the routine may write. The return address lies between the
two ranges. -/
def area (L : Layout) (sp : Word) : List (Word × Nat) :=
  [(sp, L.frame), (sp + word (L.frame + 8), L.args)]

/-- A field lies in one of the two parts. -/
def Fits (L : Layout) (off n : Nat) : Prop :=
  off + n ≤ L.frame ∨ L.frame + 8 ≤ off ∧ off + n ≤ L.top

instance instDecidableFits (L : Layout) (off n : Nat) : Decidable (L.Fits off n) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- Both parts end before the end of the slots. -/
theorem Fits.inside {L : Layout} {off n : Nat} (h : L.Fits off n) : off + n ≤ L.top := by
  unfold Fits top at *
  omega

end Layout

end BtcLean.Impl.ISA.X86
