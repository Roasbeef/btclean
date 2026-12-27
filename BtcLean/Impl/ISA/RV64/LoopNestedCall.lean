import BtcLean.Impl.ISA.RV64.LoopNestedEnding
import BtcLean.Impl.ISA.RV64.LoopScriptHash

/-!
  # The call of Execute for a witness program inside P2SH on RV64

  Checked claims:
  * The module states the premises on the machine at the entry of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)

/-- The machine is at the entry of Execute with a new engine for the input script
`(S 0).1` and the output script `(S 1).1`. The engine holds the version-zero program of
the redeem script. The witness of the input has the given items, with the last one first.
The number `big` bounds the heap for a copy of a stack, and `more` is the additional heap for a
long witness. -/
structure NestedCall (j : Job) (S : Scripts) (w : Turn) (link : Word) (index : Nat) (prog : Word)
    (program : List UInt8) (wit : Word) (items : List Item) (room big more : Nat) (s : State) :
    Prop where
  /-- The registers, the stack and the engine. -/
  called : Called (Job.at_ j S 0) w link s
  /-- The list has two scripts, and the engine starts at the first one. -/
  list : j.pl.count = 2 ∧ j.pl.index = 0
  /-- The engine is new. -/
  fresh : w.st = .initial [] 0 ∧ w.pos = 0
  /-- The program and the witness. -/
  asks : WitnessHeld j.p j.pl.vm index prog program wit items room w.I s.mem ∧
    Programs j.pl.vm prog program.length s.mem
  /-- The list has no room for a third script. -/
  cap : readLE s.mem (j.pl.vm + 144) 8 = 2
  /-- The list is an input. -/
  records : Span (Seen j.p w.I) j.pl.table 48
  /-- The caller owns the frame of Execute. -/
  top : 48 ≤ w.a.top
  /-- The heap for all scripts. -/
  rich : redeemBudget j S (programBudget j j.fee big + more) big ≤ w.spare

end BtcLean.Impl.ISA.RV64.Loop
