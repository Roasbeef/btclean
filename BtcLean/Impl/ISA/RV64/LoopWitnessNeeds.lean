import BtcLean.Impl.ISA.RV64.LoopNeeds
import BtcLean.Impl.ISA.RV64.LoopVerifyNeeds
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
    (e sum inner deep big : Nat) : Prop where
  /-- The signature opcodes in the witness script. -/
  program : ProgramNeeds (j.core.plain inner) lib V E spend e sum
  /-- The code of verifyWitnessProgram. -/
  code : ∀ I m, j.extra I m →
    Linked j.p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram)
  /-- The builder of the key hash script and its callees. -/
  pay : ∀ I m, j.extra I m → WitnessKeyHash.PayTools j.p lib j.H I m deep
  /-- A valid assertion cache is there for each memory with room for that script. -/
  cached : ∀ m, WitnessKeyHash.payCost j.H ≤ j.H.room m → writerAssert.Cached j.p j.H m
  /-- The stack for the builder. -/
  stack : deep + 528 ≤ j.need
  /-- The heap for a copy of the stack. -/
  copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big

end BtcLean.Impl.ISA.RV64.Loop
