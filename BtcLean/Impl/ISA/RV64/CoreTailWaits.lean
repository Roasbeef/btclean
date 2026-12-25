import BtcLean.Impl.ISA.RV64.CoreDeletePiece

/-!
  # The record `TailWaits`

  The registers while the rest of the script waits.

  Checked claims:
  * The registers survive a call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.same Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script src data a : Word} {cap size found n : Nat}

/-- The registers while the rest of the script waits. -/
structure TailWaits (g r : Nat → Word) (sp script src : Word) (found n : Nat) : Prop where
  /-- The stack pointer. -/
  top : r 2 = sp
  /-- S0: the rest of the script. -/
  first : r 8 = src
  /-- S1: its length. -/
  raw : r 9 = word n
  /-- S2: the same after a sign extension. -/
  rest : r 18 = word n
  /-- S3: the number of matches. -/
  found : r 19 = word found
  /-- S7: the end of the script. -/
  last : r 23 = src + word n
  /-- S8: the script object. -/
  script : r 24 = script
  /-- The global pointer is the caller's. -/
  global : r 3 = g 3
  /-- The thread pointer is the caller's. -/
  thread : r 4 = g 4

/-- The registers survive a call. -/
theorem TailWaits.call {t : Nat → Word} (h : TailWaits g r sp script src found n)
    (top : t 2 = r 2) (kept : ∀ j ∈ saved, t j = r j) : TailWaits g t sp script src found n := by
  rw [saved_all] at kept
  obtain ⟨r2, r8, r9, r18, r19, r23, r24, r3, r4⟩ := h
  constructor <;> simp [*]

end BtcLean.Impl.ISA.RV64.CoreSpend
