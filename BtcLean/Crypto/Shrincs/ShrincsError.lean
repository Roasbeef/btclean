/-!
  # SHRINCS errors

  The two error values of the reference (`ShrincsError` and its subclasses
  `InvalidFxmssStructure` and `WotsCGrindExhausted`). Fallible functions
  return `Except ShrincsError α`, the reference's `Result[α, ...]`.
-/

namespace BtcLean.Shrincs

/-- A SHRINCS error value. -/
inductive ShrincsError where
  /-- `InvalidFxmssStructure`: the FXMSS structure names an unknown shape or a
  balanced depth above `BXMSS_MAX_DEPTH`. -/
  | invalidFxmssStructure
  /-- `WotsCGrindExhausted`: no WOTS+C grinding counter yields the required
  sum. -/
  | wotsCGrindExhausted
  deriving DecidableEq, Repr

end BtcLean.Shrincs
