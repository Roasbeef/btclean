import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteRetained

/-!
  # Finite checked paths through the deletion loop

  The reader runs directly from the loaded bytes. Only the two
  empty-suffix insertions can use the external move response.

  Checked claims:
  * Checked paths compose with either linked zero-count move.
  * Before publication the composed writes stay inside the two private frames.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- A scan segment consists entirely of checked instructions or of a
checked path to one of the two zero-count moves with its actual reply. -/
def DeleteLeg (s t : State) : Prop :=
  CheckedTrace permissions s t ∨ ∃ link src dst,
    (link = coreRV64FindAndDeleteBase + 164 ∨ link = coreRV64FindAndDeleteBase + 592) ∧
    ZeroMove link deleteFrame src dst s t

/-- Any finite sequence of scan segments, with no abstract comparison
or script-reader responses. -/
def DeleteSteps (s t : State) : Prop := Relation.ReflTransGen DeleteLeg s t

/-- A path of ordinary instructions is already a finite scan execution. -/
theorem DeleteSteps.checked (path : CheckedTrace permissions s t) : DeleteSteps s t :=
  Relation.ReflTransGen.single (.inl path)

/-- An insertion that moves no suffix and resumes at the count update
is a finite segment of the scan. -/
theorem DeleteSteps.shift {src dst : Word}
    (move : ZeroMove (coreRV64FindAndDeleteBase + 164) deleteFrame src dst s t) :
    DeleteSteps s t :=
  Relation.ReflTransGen.single (.inr ⟨_, _, _, .inl rfl, move⟩)

/-- Two finite scan executions compose at their shared state. -/
theorem DeleteSteps.trans (h : DeleteSteps s t) (tail : DeleteSteps t u) :
    DeleteSteps s u :=
  Relation.ReflTransGen.trans h tail

/-- The scan can be followed by any checked sequence of ordinary instructions. -/
theorem DeleteSteps.append (h : DeleteSteps s t) (tail : CheckedTrace permissions t u) :
    DeleteSteps s u :=
  h.trans (.checked tail)

/-- Consecutive uses of the same scratch interval preserve every
other read from the original caller. -/
theorem deleteFrames {final : Memory} (left : Framed m heap deleteScratch 336)
    (right : Framed heap final deleteScratch 336) :
    Framed m final deleteScratch 336 :=
  fun _ _ gap => (right _ _ gap).trans (left _ _ gap)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
