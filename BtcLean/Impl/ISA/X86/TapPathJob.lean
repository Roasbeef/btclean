import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.LoopRedeemJob

/-!
  # The fixed facts for a spend of a Taproot output on x86-64

  The code, the constants, the transaction and the two scripts of a spend with
  a version-one program are inputs, and no step of btcd's Execute changes them.

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Loop (SpendInputs)
open BtcLean.Script (SpendContext)

/-- The fixed facts about the memory of one spend. The list `S` has the input script and the
output script. The engine holds the signature cache `sc`, which `C` allows. -/
structure TapInputs (p : Permissions) (ctx : SpendContext) (pl : Place) (S : Scripts)
    (I : Word → Prop) (m : Memory) (sc : Word := 0)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Prop where
  /-- The program, the transaction and the scripts. -/
  inputs : SpendInputs p ctx pl S I m 0 sc C
  /-- The code and the constants that Step uses between two scripts. -/
  image : PayToHash.Image p I m
  /-- The code of verifyWitnessProgram. -/
  code : Linked p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram)

variable {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts} {I J : Word → Prop}
  {m heap : Memory} {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem TapInputs.steady (h : TapInputs p ctx pl S I m sc C)
    (same : ∀ x, I x → J x ∧ heap x = m x) : TapInputs p ctx pl S J heap sc C where
  inputs := h.inputs.steady same
  image := h.image.steady same
  code := h.code.steady same

/-- The run of a spend `ctx` with the script flags `flags`. One opcode may take `fee` bytes from
the heap, and it needs `need` bytes of the stack. The engine holds the signature cache `sc`, which
`C` allows. -/
def tapJob (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext) (pl : Place)
    (S : Scripts) (fee need : Nat) (sc : Word := 0)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Job where
  p := p
  H := H
  ctx := ⟨flags, .base, ctx.signatureChecker none none, []⟩
  pl := pl
  extra I m := TapInputs p ctx pl S I m sc C
  steady _ _ _ _ h same := h.steady same
  fee := fee
  need := need

end BtcLean.Impl.ISA.X86.WitnessTap
