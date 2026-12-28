import BtcLean.Impl.ISA.BlockRules.CommitmentOutput
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # btcd's variable with the header of a witness commitment on x86-64

  `WitnessMagicBytes` is a slice variable of the package `blockchain`. The program
  sets it before `main` starts, and no function changes it after that. This is an
  assumption about the start of the program and not a part of the code.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

/-- The variable has the six bytes of the header. -/
structure WitnessMagic (G : Program) (S : Given) : Prop where
  /-- The variable can be read. -/
  shown : Shown (reads G.p) 8 (0xfb0b00#64, 24)
  /-- No function changes it. -/
  own : Within S.I (0xfb0b00#64, 24)
  /-- The pointer. -/
  data : readLE S.start 0xfb0b00#64 8 = 0xf4ae8c#64
  /-- The length. -/
  size : readLE S.start 0xfb0b08#64 8 = 6#64
  /-- The bytes. -/
  text : Text G.base S 0xf4ae8c#64 commitmentHeader

end BtcLean.Impl.ISA.X86.Go
