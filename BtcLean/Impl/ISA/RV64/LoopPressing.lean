import BtcLean.Impl.ISA.RV64.LoopPressedEvery
import BtcLean.Impl.ISA.RV64.LoopPressedStep

/-!
  # executeOpcode with more than 1,000 items and the image of btcd on RV64

  Checked claims:
  * With the image of btcd and the runtime of Go, executeOpcode leaves an error or too
    many items for every opcode that can add an item. One opcode may take `bulk` from
    the heap.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (Permitted rvData)

variable {j : Job} {lib : Library} {depth cost d F bulk : Nat}

/-- What Step needs from executeOpcode if there are too many items. -/
theorem pressing_of (P : PressNeeds (j.pay bulk) lib depth cost d)
    (data : Permitted j.p.readable rvData)
    (message : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ bulk) :
    Pressing ((j.pay F).under 176) lib bulk := fun v J s some' e c =>
  execute_pressed (j := (j.pay bulk).under 104)
    ⟨fun I m x => (P.image I m x).texts _ (by in_image),
      fun I m x => LoopImage.dispatches (G := P.ground I m) (P.image I m x),
      fun v m x => LoopImage.error (G := Handler.ground ((j.pay bulk).under 104) v m)
        (P.image _ m x) P.calls data, message⟩
    (pressed_every P some') e { c with }

end BtcLean.Impl.ISA.RV64.Loop
