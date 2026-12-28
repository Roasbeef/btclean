import BtcLean.Impl.ISA.RV64.Chain.StringAt
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The constants of `ConnectTip` on x86-64

  The program reads these words from the constant data of the binary. The loader of the system has
  written the addresses among them.

  Checked claims:
  * `LogWords` states the assumptions. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The words. They lead to the tables of functions for the destructor of a stream. -/
structure LogWords (p : Permissions) (m : Memory) : Prop where
  /-- The list of the tables for the parts of a stream. -/
  list : Given (user p) 8 (16502168#64, 8) ∧ readLE m 16502168#64 8 = 16502104#64
  /-- Its second word. -/
  second : Given (user p) 8 (16502176#64, 8) ∧ readLE m 16502176#64 8 = 16502144#64
  /-- The place of the last part in a stream. -/
  shift : Given (user p) 8 (16502080#64, 8) ∧ readLE m 16502080#64 8 = 112#64

end BtcLean.Impl.ISA.X86.Chain
