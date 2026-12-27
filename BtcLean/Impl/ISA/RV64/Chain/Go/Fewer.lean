import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # A function that reads a part of a range

  Checked claims:
  * `Separate.smaller`, `Ready.smaller`: the ranges to read can become smaller.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l l' : List (Word × Nat)}
  {depth cost : Nat}

/-- Parts of the ranges to read meet no range to write. -/
theorem Separate.smaller (h : Separate rs l) (part : Covered l' l) : Separate rs l' := by
  induction rs with
  | nil => trivial
  | cons s rs ih =>
    refine ⟨fun t mem => ?_, ih h.2⟩
    rcases List.mem_append.mp mem with one | one
    · exact h.1 t (List.mem_append_left _ one)
    · obtain ⟨q, two, sub⟩ := part t one
      exact fun x hit other => h.1 q (List.mem_append_right _ two) x hit (sub x other)

/-- A function that reads less can start too. -/
theorem Ready.smaller (h : Ready G S r m rs l depth cost) (part : Covered l' l) :
    Ready G S r m rs l' depth cost :=
  { h with
    shown := fun s mem => by obtain ⟨q, one, sub⟩ := part s mem; exact (h.shown q one).part sub
    separate := h.separate.smaller part }

end BtcLean.Impl.ISA.RV64.Go
