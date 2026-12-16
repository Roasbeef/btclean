import BtcLean.Impl.ISA.X86.EvalLegacyInputChoice

/-!
  # The two selected script passes

  The first pass counts separators before the length call. The
  second pass finds the spans to hash. Both use one iterator slot.

  Checked claims:
  * The two possible script lengths fit the inline threshold and
    survive the low-word loads.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

variable {ptr tx ctx idx : Word} {n : Nat} {counting : Bool}

/-- The loop head for either the counting pass or the span pass. -/
def scanHead (counting : Bool) : Word := if counting then 484 else 617

/-- The corresponding return address after the null-output GetScriptOp call. -/
def scanLink (counting : Bool) : Word := if counting then 517 else 592

/-- The join point after the reader reports the end of the script. -/
def scanDone (counting : Bool) : Word := if counting then 531 else 856

/-- The common register invariant between token reads. In the counting pass
RBX is the zero separator count and R13 holds the inline script pointer. -/
def ScanRegs (r : Nat → Word) (sp ptr tx ctx idx : Word) (counting : Bool) : Prop :=
  r 4 = sp ∧ r 5 = sp + 156 ∧ r 12 = sp + 168 ∧ r 14 = idx ∧ r 15 = tx ∧
    r 3 = (if counting then 0 else ptr) ∧ r 13 = (if counting then ptr else ctx)

/-- Each possible P2PKH length survives the four-byte load unchanged. -/
theorem scriptWord (len : n = 4 ∨ n = 25) :
    ((word n).truncate 32).zeroExtend 64 = word n ∧
      ((word n).toNat < 28) := by
  rcases len with rfl | rfl <;> decide

/-- Both possible stored sizes take the inline arm of the actual
unsigned comparison with the capacity of 28 bytes. -/
theorem scriptSmall (len : n = 4 ∨ n = 25) :
    decide ((word n).toNat < (((28 : Word).truncate 32).zeroExtend 64).toNat) = true := by
  rcases len with rfl | rfl <;> decide

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
