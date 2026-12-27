import BtcLean.Impl.ISA.X86.GoBlock.Shape
import BtcLean.Impl.ISA.X86.Reflect.Command
import BtcLean.Impl.ISA.X86.Reflect.Return

/-!
  # Where a pass keeps the old chaining words

  Checked claims:

  * `OldPlace.has` compares a recorded state with the named word at a place
-/

namespace BtcLean.Impl.ISA.X86.GoBlock

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect

/-- The place of an old chaining word during the rounds. -/
inductive OldPlace where
  /-- The low half of a register. -/
  | reg (i : Nat)
  /-- Four bytes of the frame. -/
  | slot (offset : Nat)

/-- The recorded state has the named word there. -/
def OldPlace.has (s : Snapshot) (k : Nat) : OldPlace → Bool
  | .reg i => (s.reg i).fits (.whole (.word .loose (.name k)))
  | .slot o => ((nth Cells.unknown (o / 8) (nth [] 0 s.cells)).half (Nat.ble 4 (o % 8))).fits
      (.some (.name k))

end BtcLean.Impl.ISA.X86.GoBlock
