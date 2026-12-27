import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # The constants of `ConnectTip`

  The program reads these words from the constant data of the binary. The loader of the system has
  written the addresses among them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The words. They lead to the tables of functions for the destructor of a stream, and there are
three numbers for the size of a vector with elements of 24 bytes. -/
structure LogWords (p : Permissions) (m : Memory) : Prop where
  /-- The table of the class `std::ostringstream`. -/
  stream : Given p 8 (13648712#64, 8) ∧ readLE m 13648712#64 8 = 13616840#64
  /-- The table of the class `std::stringbuf`. -/
  buffer : Given p 8 (13650912#64, 8) ∧ readLE m 13650912#64 8 = 13616408#64
  /-- The table of the class `std::streambuf`. -/
  plain : Given p 8 (13648704#64, 8) ∧ readLE m 13648704#64 8 = 13618424#64
  /-- The table of the class `std::ios_base`. -/
  base : Given p 8 (13658072#64, 8) ∧ readLE m 13658072#64 8 = 13612264#64
  /-- The list of the tables for the parts of a stream. -/
  list : Given p 8 (13655208#64, 8) ∧ readLE m 13655208#64 8 = 13616808#64
  /-- Its second word. -/
  second : Given p 8 (13616816#64, 8) ∧ readLE m 13616816#64 8 = 13616752#64
  /-- Its third word. -/
  third : Given p 8 (13616824#64, 8) ∧ readLE m 13616824#64 8 = 13616792#64
  /-- The place of the last part in a stream. -/
  shift : Given p 8 (13616728#64, 8) ∧ readLE m 13616728#64 8 = 112#64
  /-- The largest number of elements. -/
  most : Given p 8 (9401176#64, 8) ∧ readLE m 9401176#64 8 = 384307168202282325#64
  /-- The inverse of three. -/
  inverse : Given p 8 (9389256#64, 8) ∧ readLE m 9389256#64 8 = 12297829382473034411#64
  /-- The inverse of three for a shorter number. -/
  short : Given p 8 (9389264#64, 8) ∧ readLE m 9389264#64 8 = 768614336404564651#64

end BtcLean.Impl.ISA.RV64.Chain
