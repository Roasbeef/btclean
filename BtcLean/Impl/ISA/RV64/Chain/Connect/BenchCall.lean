import BtcLean.Impl.ISA.RV64.Chain.ClockLibrary

/-!
# The functions for the time measurements of `ConnectBlock`

`ConnectBlock` measures the time of its phases. It writes the results to the log when the user has
asked for the log category `bench`.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The functions. -/
inductive BenchCall where
  /-- `std::chrono::steady_clock::now`. -/
  | now
  /-- `LogInstance`. -/
  | log
  /-- `BCLog::Logger::WillLogCategoryLevel` for the category `bench`. -/
  | level
  /-- `LogAcceptCategory` for the category `bench`. -/
  | accept

/-- The linked address. -/
def BenchCall.base : BenchCall → Word
  | .now => 0x86254e#64
  | .log => 0x60b394#64
  | .level => 0x60b6c0#64
  | .accept => 0x2c26c2#64

/-- The arguments: the category `bench` and the level `Debug`. -/
def BenchCall.Arguments (r : Nat → Word) : BenchCall → Prop
  | .now | .log => True
  | .level => r 11 = 16#64 ∧ r 12 = 1#64
  | .accept => r 10 = 16#64 ∧ r 11 = 1#64

/-- The functions that answer whether the log accepts a message. -/
def BenchCall.asks : BenchCall → Bool
  | .level | .accept => true
  | _ => false

end BtcLean.Impl.ISA.RV64.Chain
