import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.X86.LoopEndNeeds

/-!
  # What the change between two scripts needs on x86-64

  Checked claims:
  * The structure `TurnNeeds` lists the code, the runtime calls and the facts on
    the list of scripts that the proofs of the change use.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop

/-- What the end of a script needs besides the state of the loop. The runtime
calls get `d` bytes of the stack. -/
structure TurnNeeds (j : Job) (lib : Library) (d : Nat) (S : Scripts) : Prop
    extends EndNeeds j lib d where
  /-- The number of scripts is small. -/
  few : j.pl.count < 2 ^ 61
  /-- The scripts of the list. -/
  entry : ∀ I m, j.extra I m → ∀ i < j.pl.count,
    ScriptAt j.p I m j.pl.table i (S i).2.1 (S i).2.2 (S i).1
  /-- btcd has parsed them. -/
  parsed : ∀ i < j.pl.count, Spend.Parses (S i).1

end BtcLean.Impl.ISA.X86.Loop
