import BtcLean.Impl.ISA.LoopJob
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # What the loop needs for a key spend on x86-64

  Besides the premises for all spends, a spend by the key path of Taproot needs
  the code of the check, the runtime services behind it and a valid cache of
  the type assertions.

  Checked claims:
  * The premises depend only on the inputs of the loop and on the room of the
    heap, so every step of the loop keeps them.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.ISA.Loop (Job)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot (BuildTools spend)

/-- The premises for the check of a key spend. The heap has at least `low` free bytes while the
loop runs. -/
structure KeyNeeds (j : Job) (lib : Library) (d e fee most low : Nat) : Prop where
  /-- The code of verifyWitnessProgram. -/
  code : ∀ I m, j.extra I m →
    Linked j.p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram)
  /-- The code of verifyTaprootKeySpend. -/
  spend : ∀ I m, j.extra I m → Linked j.p I m (spend, btcdAMD64VerifyTaprootKeySpend)
  /-- The code and the services behind it. -/
  tools : ∀ I m, j.extra I m → BuildTools j.p lib j.H d I m e fee most
  /-- With enough heap the cache of the type assertion is valid. -/
  cached : ∀ m, low ≤ j.H.room m → writerAssert.Cached j.p j.H m
  /-- The stack is deep enough for the check. -/
  deep : 16 ≤ e ∧ e + 1104 ≤ j.need

end BtcLean.Impl.ISA.X86.WitnessKeyPath
