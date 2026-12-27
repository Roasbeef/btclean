import BtcLean.Impl.ISA.RV64.LoopVerifyNeeds
import BtcLean.Impl.ISA.RV64.WitnessStartLongNeeds

/-!
  # What Step needs to call verifyWitnessProgram for any number of items on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Method (RowPrice StackNeeds)
open BtcLean.Impl.ISA.RV64.WitnessStart (StartCode)

/-- The code of verifyWitnessProgram and of its callees, on every table of the main stack. The
runtime may use `d` bytes of stack to move the table, and `rate` bytes pay for each item. -/
structure CrossNeeds (j : Job) (lib : Library) (e depth fee d rate : Nat) : Prop where
  /-- The engine starts with room for 1,003 items. -/
  three : j.pl.rows = 1003
  /-- The code of the function and of its callees. -/
  code : ∀ v m main rows, j.extra v.I m →
    StartCode { ground j v m with main := main, rows := rows } lib e depth fee
  /-- The code of setStack and of its callees. -/
  stack : ∀ I m, j.extra I m → StackNeeds j.p lib j.H I m
  /-- The runtime can move the table. -/
  grows : GrowsRows j.p lib j.H d
  /-- The price of a longer table. -/
  price : RowPrice j.H rate
  /-- The stack. -/
  deep : 744 ≤ j.need ∧ 496 + d ≤ j.need

end BtcLean.Impl.ISA.RV64.Loop
