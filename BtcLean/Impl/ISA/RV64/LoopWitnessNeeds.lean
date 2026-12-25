import BtcLean.Impl.ISA.RV64.LoopProgramCallNeeds
import BtcLean.Impl.ISA.RV64.ProgramNeeds

/-!
  # What a version-zero witness program needs in btcd's loop on RV64

  These premises come on top of those for a spend without a witness program.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)

/-- The additional premises for a version-zero program. The builder of the key hash
script may use `deep` bytes of stack for its calls, and the number `big` bounds the heap
for a copy of the stack. -/
structure WitnessNeeds (j : Job) (lib : Library) (V E : Service) (spend : SpendContext)
    (e sum inner deep big : Nat) : Prop extends ProgramCallNeeds j lib deep big where
  /-- The signature opcodes in the witness script. -/
  program : ProgramNeeds (j.core.plain inner) lib V E spend e sum

end BtcLean.Impl.ISA.RV64.Loop
