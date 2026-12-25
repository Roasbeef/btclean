import BtcLean.Impl.ISA.RV64.LoopScriptHash

/-!
  # The call of btcd's Execute for one input on RV64

  NewEngine makes an engine with two scripts and empty stacks. This module
  states the state of the machine at the call of Execute for such an engine.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)

/-- The machine is at the entry of Execute with a new engine for the input script
`(S 0).1` and the output script `(S 1).1`. If the input script is empty, then the
engine starts at the output script. The number `big` bounds the heap for a copy of
the stack. -/
structure InputCall (j : Job) (S : Scripts) (w : Turn) (link : Word) (big : Nat) (s : State) :
    Prop where
  /-- The registers, the stack and the engine. -/
  called : Called (Job.at_ j S (nextIndex S 0 2)) w link s
  /-- The list has two scripts, and the engine starts at the first one that is not
  empty. -/
  list : j.pl.count = 2 ∧ j.pl.index = 0 ∧ ((S 0).1 = [] → (S 1).1 ≠ [])
  /-- The engine is new. -/
  fresh : w.st = .initial [] 0 ∧ w.pos = 0
  /-- There is no witness program. -/
  plain : readLE s.mem (j.pl.vm + 392) 8 = 0
  /-- The list has no room for a third script. -/
  cap : readLE s.mem (j.pl.vm + 144) 8 = 2
  /-- The list is an input. -/
  records : Span (Seen j.p w.I) j.pl.table 48
  /-- The caller owns the frame of Execute. -/
  top : 48 ≤ w.a.top
  /-- The heap for a copy of the stack. -/
  copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big
  /-- The heap for all scripts. -/
  rich : hashBudget j S big ≤ w.spare

end BtcLean.Impl.ISA.RV64.Loop
