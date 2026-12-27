import BtcLean.Impl.ISA.Tape.Atom
import BtcLean.Impl.ISA.Tape.Fact
import BtcLean.Impl.ISA.Tape.Operand
import BtcLean.Impl.ISA.Tape.Sum
import BtcLean.Impl.ISA.Tape.Tree

/-!
  # The state of the analysis

  The unknowns, the known quotients and the words of a run.
-/

namespace BtcLean.Impl.ISA.Tape

/-- The state of the analysis. -/
structure Domain where
  /-- The unknowns. -/
  atoms : Tree Atom
  /-- The number of unknowns. -/
  count : Nat
  /-- The known quotients. -/
  facts : Tree Fact
  /-- The words of the run. -/
  nodes : Tree Sum
  /-- The number of words. -/
  size : Nat
  deriving Repr, Inhabited

end BtcLean.Impl.ISA.Tape
