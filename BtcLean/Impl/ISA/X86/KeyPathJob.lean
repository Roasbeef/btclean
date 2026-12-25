import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.LoopRedeemJob
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # The fixed facts for a key spend on x86-64

  The code, the constants, the transaction and the two scripts of a spend by the
  key path of Taproot are inputs, and no step of btcd's Execute changes them.

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (SpendContext)

/-- The code and the services for the check of a key spend depend only on the inputs. -/
theorem Taproot.BuildTools.steady {p : Permissions} {lib : Library} {H : GoHeap}
    {depth e fee most : Nat} {I J : Word → Prop} {m heap : Memory}
    (h : Taproot.BuildTools p lib H depth I m e fee most) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Taproot.BuildTools p lib H depth J heap e fee most where
  verify := { h.verify with
    hash := { h.verify.hash with
      texts := fun t mem => (h.verify.hash.texts t mem).steady same
      constants := fun t mem => (h.verify.hash.constants t mem).steady same
      types := fun k => (h.verify.hash.types k).steady same
      wire := h.verify.hash.wire.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2 }
    texts := fun t mem => (h.verify.texts t mem).steady same
    table := h.verify.table.steady same
    quiet := ⟨span_steady h.verify.quiet.1 same,
      (read_steady h.verify.quiet.1 same).trans h.verify.quiet.2⟩ }
  parse := { h.parse with
    texts := fun t mem => (h.parse.texts t mem).steady same
    type := h.parse.type.steady same }
  text := h.text.steady same

namespace WitnessKeyPath

open BtcLean.Impl.ISA.X86.Loop (SpendInputs)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools spend)

/-- The fixed facts about the memory of one key spend. The list `S` has the input script and the
output script. A call of the library may use `e` bytes of stack and takes at most `fee` from the
heap, and its message has at most `most` bytes. -/
structure KeyInputs (p : Permissions) (lib : Library) (H : GoHeap) (ctx : SpendContext)
    (pl : Place) (S : Scripts) (e fee most : Nat) (I : Word → Prop) (m : Memory) : Prop where
  /-- The program, the transaction and the scripts. -/
  inputs : SpendInputs p ctx pl S I m
  /-- The code and the constants that Step uses between two scripts. -/
  image : PayToHash.Image p I m
  /-- The code of verifyWitnessProgram. -/
  code : Linked p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram)
  /-- The code of verifyTaprootKeySpend. -/
  spend : Linked p I m (spend, btcdAMD64VerifyTaprootKeySpend)
  /-- The code and the services behind it. -/
  tools : BuildTools p lib H (e + 8) I m e fee most

variable {p : Permissions} {lib : Library} {H : GoHeap} {ctx : SpendContext} {pl : Place}
  {S : Scripts} {e fee most : Nat} {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem KeyInputs.steady (h : KeyInputs p lib H ctx pl S e fee most I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : KeyInputs p lib H ctx pl S e fee most J heap where
  inputs := h.inputs.steady same
  image := h.image.steady same
  code := h.code.steady same
  spend := h.spend.steady same
  tools := h.tools.steady same

/-- The run of a key spend `ctx` with the script flags `flags`. One opcode may take `price` bytes
from the heap, and it needs `need` bytes of the stack. -/
def keyJob (p : Permissions) (lib : Library) (H : GoHeap) (flags : Script.Flags)
    (ctx : SpendContext) (pl : Place) (S : Scripts) (e fee most price need : Nat) : Job where
  p := p
  H := H
  ctx := ⟨flags, .base, ctx.signatureChecker none none, []⟩
  pl := pl
  extra := KeyInputs p lib H ctx pl S e fee most
  steady _ _ _ _ h same := h.steady same
  fee := price
  need := need

end WitnessKeyPath

end BtcLean.Impl.ISA.X86
