import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # The ranges of btcd's processOrphans

  Checked claims: none. This module has the ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The parts of the frame of processOrphans, the arguments of its caller and two fields of the
BlockChain at `b`. The array of hashes is at first at `sp + 144`. -/
abbrev orphanFrame (sp b : Word) : List (Word × Nat) :=
  [(sp, 8), (sp + 8#64, 40), (sp + 48#64, 96), (sp + 144#64, 80), (sp + 232#64, 24),
    (b + 240#64, 16), (b + 124#64, 24)]

end BtcLean.Impl.ISA.RV64.Chain
