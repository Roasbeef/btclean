import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `Maker`

  This type belongs to `MessageLibrary.lean`:
  the messages that Core prints on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

/-- The three functions. -/
inductive Maker where
  /-- `uint256::ToString`. -/
  | hash
  /-- `tinyformat::format<std::string, std::string>`. -/
  | pair
  /-- `tinyformat::format<char[23]>`. -/
  | named

end BtcLean.Impl.ISA.RV64.Chain
