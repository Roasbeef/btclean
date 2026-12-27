import BtcLean.Impl.ISA.RV64.Chain.Go.BigGlobal
import BtcLean.Impl.ISA.X86.Chain.Go.Clock

/-!
  # The global variables that btcd's header checks read

  These variables lie in the writable part of the binary. The program sets them
  before `main` starts, and no function changes them after that. Their values
  are an assumption about the start of the program and not a part of the code.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.RV64.Go (Given BigGlobal)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The variables have the values that the start of the program gives them. -/
structure BtcdGlobals (G : Program) (S : Given) : Prop where
  /-- The variable `time.Local` can be read. -/
  zone_shown : Shown (reads G.p) 8 (0xf97060#64, 8)
  /-- No function changes it. -/
  zone_own : Within S.I (0xf97060#64, 8)
  /-- It points to the local time zone. -/
  zone : readLE S.start 0xf97060#64 8 = localZone
  /-- The variable `bigOne` of the package `workmath`. -/
  one : ∃ a d len cap, BigGlobal G.base S 0xfb1118#64 a d len cap 1
  /-- The variable `oneLsh256` of the package `workmath`. -/
  most : ∃ a d len cap, BigGlobal G.base S 0xfb1120#64 a d len cap (2 ^ 256)

end BtcLean.Impl.ISA.X86.Chain
