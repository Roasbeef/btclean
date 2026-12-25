import BtcLean.Impl.ISA.X86.LoopProgramImage
import BtcLean.Impl.ISA.X86.LoopRedeemJob
import BtcLean.Impl.ISA.X86.LoopWitnessGiven

/-!
  # The fixed facts for a spend with a witness program on x86-64

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SpendContext)

/-- The fixed facts about the memory of one spend with a version-zero witness program. The
list `S` has the input script and the output script. The mark is 1 for a program inside
P2SH. -/
structure ProgramInputs (p : Permissions) (ctx : SpendContext) (pl : Place) (S : Scripts)
    (I : Word → Prop) (m : Memory) (mark : Word := 0) : Prop where
  /-- The program, the transaction and the scripts. -/
  inputs : SpendInputs p ctx pl S I m mark
  /-- The code and the constants that Step uses between two scripts. -/
  image : PayToHash.Image p I m
  /-- The code of the witness signature hash. -/
  digest : WitnessImage p I m
  /-- The code of verifyWitnessProgram. -/
  verify : ProgramImage p I m
  /-- The amount and the cached hashes. -/
  given : WitnessGiven p ctx pl.vm I m

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem ProgramInputs.steady {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {I J : Word → Prop} {m heap : Memory} {mark : Word} (h : ProgramInputs p ctx pl S I m mark)
    (same : ∀ x, I x → J x ∧ heap x = m x) : ProgramInputs p ctx pl S J heap mark where
  inputs := h.inputs.steady same
  image := h.image.steady same
  digest := h.digest.steady same
  verify := h.verify.steady same
  given := h.given.steady same

/-- The run of such a spend `ctx` with the script flags `flags`. One opcode may
take `fee` bytes from the heap, and it needs `need` bytes of the stack. -/
def programJob (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext)
    (pl : Place) (S : Scripts) (fee need : Nat) (mark : Word := 0) : Job where
  p := p
  H := H
  ctx := ⟨flags, .base, ctx.signatureChecker none none, []⟩
  pl := pl
  extra I m := ProgramInputs p ctx pl S I m mark
  steady _ _ _ _ h same := h.steady same
  fee := fee
  need := need

end BtcLean.Impl.ISA.X86.Loop
