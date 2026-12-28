import BtcLean.Impl.ISA.BlockRules.CommitmentOutput
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # btcd's variable with the header of a witness commitment

  `WitnessMagicBytes` is a slice variable of the package `blockchain`. The program
  sets it before `main` starts, and no function changes it after that. This is an
  assumption about the start of the program and not a part of the code.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The variable has the six bytes of the header. -/
structure WitnessMagic (G : Program) (S : Given) : Prop where
  /-- The variable can be read. -/
  shown : Shown G.p.readable 8 (0xa71ac0#64, 24)
  /-- No function changes it. -/
  own : Within S.I (0xa71ac0#64, 24)
  /-- The pointer. -/
  data : readLE S.start 0xa71ac0#64 8 = 0xa10e8c#64
  /-- The length. -/
  size : readLE S.start 0xa71ac8#64 8 = 6#64
  /-- The bytes. -/
  text : Text G S 0xa10e8c#64 commitmentHeader

end BtcLean.Impl.ISA.RV64.Go
