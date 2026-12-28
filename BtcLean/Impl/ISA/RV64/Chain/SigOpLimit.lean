import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The limit of signature operations that btcd prints on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The word 80000 that the error for the signature operation cost points at. -/
structure SigOpLimit (G : Program) (S : Given) : Prop where
  /-- Its bytes are those of the binary. -/
  word : Constant S 0x5e2f90#64 #[0x80, 0x38, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]
  /-- It can be read. -/
  shown : Shown G.p.readable 8 (0x5e2f90#64, 8)

end BtcLean.Impl.ISA.RV64.Chain
