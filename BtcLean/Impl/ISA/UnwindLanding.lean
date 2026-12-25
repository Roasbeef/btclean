/-!
  # Where control goes if a call throws

  The exception table of a function gives one of three answers for a call.
-/

namespace BtcLean.Impl.ISA.Unwind

/-- Where control goes if a call throws. -/
inductive Landing where
  /-- The function has nothing to do. The search continues in its caller. -/
  | up
  /-- Cleanup code at this address, which throws again. -/
  | cleanup (pad : Nat)
  /-- A handler at this address that catches every exception. -/
  | all (pad : Nat)
  deriving DecidableEq

end BtcLean.Impl.ISA.Unwind
