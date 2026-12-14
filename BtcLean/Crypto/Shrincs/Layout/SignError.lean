/-!
  # Why a layout key refuses to sign

  The errors of btcd's `PrivateKey.Sign` that a key of `Layout/Key` can
  return, with the reference's grinding failure.
-/

namespace BtcLean.Shrincs

/-- Why `LayoutKey.sign` returned no signature. -/
inductive LayoutSignError where
  /-- `ErrContextTooLong`: the context is longer than 255 bytes. -/
  | contextTooLong
  /-- `ErrStatefulDisabled`: a stateless-only key was given a counter. -/
  | statefulDisabled
  /-- `ErrStatelessDisabled`: a stateful-only key had no leaf to sign with. -/
  | statelessDisabled
  /-- `WotsCGrindExhausted`: no WOTS+C grinding counter gives the constant
  sum. -/
  | grindExhausted
  deriving DecidableEq, Repr

end BtcLean.Shrincs
