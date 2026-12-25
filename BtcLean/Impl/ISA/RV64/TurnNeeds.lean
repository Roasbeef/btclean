import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.RV64.LoopForward

/-!
  # The record `TurnNeeds`

  What the end of a script needs besides the state of the loop.

  Checked claims: none. The module only states the type for `LoopTurns`.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

set_option maxRecDepth 100000

/-- What the end of a script needs besides the state of the loop. -/
structure TurnNeeds (j : Job) (lib : Library) (S : Scripts) : Prop where
  /-- The code of Step. -/
  code : ∀ I m, j.extra I m → StepCode j.p I m
  /-- The code of the loop. -/
  loop : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop)
  /-- The removal of the altstack. -/
  clear : ∀ I m, j.extra I m → ClearCode j.p lib j.H I m
  /-- The conversion of an error. -/
  box : ∀ v m, j.extra v.I m → BoxCode (ground j v m) lib
  /-- The stack for DropN. -/
  deep : 248 ≤ j.need
  /-- The number of scripts is small. -/
  few : j.pl.count < 2 ^ 61
  /-- The version of the engine is zero. -/
  version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0
  /-- The next scripts of the list. -/
  entry : ∀ I m, j.extra I m → ∀ i < j.pl.count, j.pl.index < i →
    ScriptAt j.p I m j.pl.table i (S i).2.1 (S i).2.2 (S i).1
  /-- btcd has parsed them. -/
  parsed : ∀ i < j.pl.count, j.pl.index < i → Spend.Parses (S i).1
  /-- They run under the legacy rules. -/
  base : j.ctx.sigVersion = .base ∧ j.pl.tap = 0

/-- The loop for the script with the number `i`. -/
abbrev Job.at_ (j : Job) (S : Scripts) (i : Nat) : Job := j.goto i (S i).2.1 (S i).2.2 (S i).1

end BtcLean.Impl.ISA.RV64.Loop
