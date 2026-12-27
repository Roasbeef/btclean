import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.RV64.LoopCaller
import BtcLean.Impl.ISA.RV64.LoopEndNeeds
import BtcLean.Impl.ISA.RV64.LoopProgramRun

/-!
  # The call of Execute for an output with a witness program on RV64

  This module only has the statement.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)

/-- The machine is at the entry of Execute with a new engine for the output script
`(S 1).1`. The input script is empty. The witness of the input has the given items, with
the last one first. The number `big` bounds the heap for a copy of the stack, and `more` is the
additional heap for a long witness. -/
structure NativeCall (j : Job) (S : Scripts) (w : Turn) (link : Word) (index : Nat) (prog : Word)
    (program : List UInt8) (wit : Word) (items : List Item) (room big more : Nat) (s : State) :
    Prop where
  /-- The registers, the stack and the engine. -/
  called : Called (Job.at_ j S 1) w link s
  /-- The list has two scripts, and the first one is empty. -/
  list : j.pl.count = 2 ∧ j.pl.index = 0 ∧ (S 0).1 = []
  /-- The engine is new. -/
  fresh : w.st = .initial [] 0 ∧ w.pos = 0
  /-- The program and the witness. -/
  program : ProgramHeld (Job.at_ j S 1) w index prog program wit items room 2 s.mem
  /-- The caller owns the frame of Execute. -/
  top : 48 ≤ w.a.top
  /-- The heap for the scripts. -/
  rich : programBudget j j.fee big + more ≤ w.spare

end BtcLean.Impl.ISA.RV64.Loop
