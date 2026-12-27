import BtcLean.Impl.ISA.X86.LoopHeadless
import BtcLean.Impl.ISA.X86.LoopProgramImage
import BtcLean.Impl.ISA.X86.LoopRedeemJob
import BtcLean.Impl.ISA.X86.LoopWitnessGiven

/-!
  # The fixed facts for a spend with a witness program on x86-64

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
  * They do not need the header of the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SpendContext)

/-- The fixed facts about the memory of one spend with a version-zero witness program. The
list `S` has the input script and the output script. The mark is 1 for a program inside
P2SH. The engine holds the signature cache `sc`, which `C` allows. -/
structure ProgramInputs (p : Permissions) (ctx : SpendContext) (pl : Place) (S : Scripts)
    (I : Word → Prop) (m : Memory) (mark : Word := 0)
    (hashed : Prop := True) (sc : Word := 0)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Prop where
  /-- The program, the transaction and the scripts. -/
  inputs : SpendInputs p ctx pl S I m mark sc C
  /-- The code and the constants that Step uses between two scripts. -/
  image : PayToHash.Image p I m
  /-- The code of the witness signature hash. -/
  digest : WitnessImage p I m
  /-- The code of verifyWitnessProgram. -/
  verify : ProgramImage p I m
  /-- The amount and the cached hashes. A script of a program with version zero uses them. -/
  given : hashed → WitnessGiven p ctx pl.vm I m

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem ProgramInputs.steady {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {I J : Word → Prop} {m heap : Memory} {mark : Word} {hashed : Prop}
    {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
    (h : ProgramInputs p ctx pl S I m mark hashed sc C)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    ProgramInputs p ctx pl S J heap mark hashed sc C where
  inputs := h.inputs.steady same
  image := h.image.steady same
  digest := h.digest.steady same
  verify := h.verify.steady same
  given yes := (h.given yes).steady same

/-- The facts without the header of the main stack hold for all inputs. -/
theorem ProgramInputs.whole {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {vm : Word} {I : Word → Prop} {m : Memory} {mark : Word} {hashed : Prop}
    {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
    (h : ProgramInputs p ctx pl S (headless vm I) m mark hashed sc C) :
    ProgramInputs p ctx pl S I m mark hashed sc C :=
  h.steady fun _ mem => ⟨mem.1, rfl⟩

/-- The facts of a spend that needs no hashes. -/
theorem ProgramInputs.unhashed {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {I : Word → Prop} {m : Memory} {mark : Word} {hashed : Prop}
    {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
    (h : ProgramInputs p ctx pl S I m mark hashed sc C) :
    ProgramInputs p ctx pl S I m mark False sc C :=
  { h with given := False.elim }

/-- The facts without the header depend only on the inputs outside it. -/
theorem ProgramInputs.thin {p : Permissions} {ctx : SpendContext} {pl : Place} {S : Scripts}
    {vm : Word} {I J : Word → Prop} {m heap : Memory} {mark : Word} {hashed : Prop}
    {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
    (h : ProgramInputs p ctx pl S (headless vm I) m mark hashed sc C)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    ProgramInputs p ctx pl S (headless vm J) heap mark hashed sc C :=
  h.steady fun x mem => ⟨⟨(same x mem.1).1, mem.2⟩, (same x mem.1).2⟩

/-- The run of such a spend `ctx` with the script flags `flags`. One opcode may
take `fee` bytes from the heap, and it needs `need` bytes of the stack. The facts do not need the
header of the main stack, because a long witness changes it. The engine has the cached hashes of
the transaction if `hashed` is so, and the signature cache `sc`, which `C` allows. -/
def programJob (p : Permissions) (H : GoHeap) (flags : Script.Flags) (ctx : SpendContext)
    (pl : Place) (S : Scripts) (fee need : Nat) (mark : Word := 0) (hashed : Prop := True)
    (sc : Word := 0) (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) :
    Job where
  p := p
  H := H
  ctx := ⟨flags, .base, ctx.signatureChecker none none, []⟩
  pl := pl
  extra I m := ProgramInputs p ctx pl S (headless pl.vm I) m mark hashed sc C
  steady _ _ _ _ h same := h.thin same
  fee := fee
  need := need

/-- Execute may leave the header of the main stack changed. -/
theorem program_headless {p : Permissions} {H : GoHeap} {flags : Script.Flags}
    {ctx : SpendContext} {pl : Place} {S : Scripts} {fee need : Nat} {mark : Word} {hashed : Prop}
    {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
    (I : Word → Prop) (m : Memory)
    (h : (programJob p H flags ctx pl S fee need mark hashed sc C).extra I m) :
    (programJob p H flags ctx pl S fee need mark hashed sc C).extra (headless pl.vm I) m :=
  ProgramInputs.steady h fun x mem => ⟨headless_twice x mem, rfl⟩

end BtcLean.Impl.ISA.X86.Loop
