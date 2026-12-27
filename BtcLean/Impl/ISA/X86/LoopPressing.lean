import BtcLean.Impl.ISA.X86.LoopPressedEvery
import BtcLean.Impl.ISA.X86.LoopPressedStep

/-!
  # executeOpcode with more than 1,000 items on x86-64

  Checked claims:
  * With the image of btcd and the runtime of Go, executeOpcode leaves an error or too
    many items for every opcode that can add an item. One opcode may take `bulk` from
    the heap.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop

variable {j : Job} {lib : Library} {f : Fees} {F bulk : Nat}

/-- What Step needs from executeOpcode if there are too many items. -/
theorem pressing_of (image : ∀ I m, j.extra I m → LoopImage j.p I m) (r : Runtime j.p lib j.H f)
    (deep : 2200 + f.stack ≤ j.need) (grows : GrowsRows j.p lib j.H f.stack)
    (message : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ bulk)
    (price : ∀ k ≤ 2 * j.pl.rows, j.H.charge 9 + j.H.charge (24 * k) ≤ bulk) :
    Pressing ((j.pay F).under 248) lib bulk := fun v J s some' e c =>
  execute_pressed (j := ((j.pay bulk).under 56).under 112) (d := f.stack)
    ⟨fun I m x => ⟨(image I m x).executes, (image I m x).error r⟩, by
      change f.stack ≤ j.need + 56 + 112
      omega, message⟩
    (pressed_every (j := (j.pay bulk).under 56) (f := f) (d := f.stack) ⟨image, r, by
      change 2200 + f.stack ≤ j.need + 56 ∧ 2200 + f.stack ≤ j.need + 56
      omega, grows, price⟩ some') e { c with }

end BtcLean.Impl.ISA.X86.Loop
