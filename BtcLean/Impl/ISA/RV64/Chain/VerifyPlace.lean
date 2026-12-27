import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The storage of btcd's verifyReorganizationValidity

  The function gets two lists of block nodes and creates three arrays. The first one is for
  the blocks to detach, the second one for the coins that they have spent, and the third one
  for the blocks to attach.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses. -/
structure VerifyPlace where
  /-- The list of the blocks to detach. -/
  down : Word
  /-- The list of the blocks to attach. -/
  up : Word
  /-- The elements of the first list. -/
  ds : List Word
  /-- The elements of the second list. -/
  ls : List Word
  /-- The nodes of the first list. -/
  vs : List Word
  /-- The nodes of the second list. -/
  ws : List Word
  /-- The array of blocks to detach. -/
  one : Word
  /-- The array of slices of spent coins. -/
  two : Word
  /-- The array of blocks to attach. -/
  three : Word
  /-- The return address. -/
  back : Word

/-- The frame, the spill area and the arrays. -/
abbrev verifyFrame (sp : Word) (J : VerifyPlace) : List (Word × Nat) :=
  [(sp, 408), (sp + 416#64, 24), (J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length),
    (J.three, 8 * J.ws.length)]

end BtcLean.Impl.ISA.RV64.Chain
