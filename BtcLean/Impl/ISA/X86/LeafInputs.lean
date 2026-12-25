import BtcLean.Impl.ISA.LoopTapBase
import BtcLean.Impl.ISA.X86.SigAddFrame
import BtcLean.Impl.ISA.X86.TapPathJob
import BtcLean.Impl.ISA.X86.TapscriptCalls
import BtcLean.Impl.ISA.X86.TaprootBuildSteady
import BtcLean.Impl.ISA.X86.TreePathSupplies
import BtcLean.Impl.ISA.X86.TreeToolsSteady

/-!
  # The fixed facts for a spend by a tapscript on x86-64

  A tapscript needs the code of the commitment check and of its own signature opcodes, and the
  arguments of the signature hash. No step of btcd's Execute changes them.

  Checked claims:
  * These facts depend only on the inputs, so the loop can carry them.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Taproot (CallTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessTap (TapInputs tapJob)
open BtcLean.Script (SpendContext)

/-- The fixed facts about the memory of one spend by a tapscript. The list `S` has the input
script and the output script. A library call needs `d` bytes of the stack and takes at most `call`
bytes from the heap, and an error takes `extra` bytes. The services accept messages of `most`
bytes. -/
structure LeafInputs (p : Permissions) (lib : Library) (H : GoHeap) (d call extra most : Nat)
    (ctx : SpendContext) (annex : Option (List UInt8)) (pl : Place) (S : Scripts)
    (I : Word → Prop) (m : Memory) : Prop extends TapInputs p ctx pl S I m where
  /-- The code and the calls of the signature check. -/
  tools : CallTools p lib H (8 + d) I m d call most
  /-- The check of the commitment. -/
  tree : TreeTools p lib H I m d call most
  /-- The scan of the script and its test. -/
  leaf : LeafTools p lib H d extra I m
  /-- The code of OP_CHECKSIGADD. -/
  add : Linked p I m SigAdd.addText
  /-- What the signature opcodes read from the engine. -/
  base : TapBase p I m pl.vm ctx annex most

variable {p : Permissions} {lib : Library} {H : GoHeap} {d call extra most : Nat}
  {ctx : SpendContext} {annex : Option (List UInt8)} {pl : Place} {S : Scripts}
  {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem LeafInputs.steady (h : LeafInputs p lib H d call extra most ctx annex pl S I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    LeafInputs p lib H d call extra most ctx annex pl S J heap where
  toTapInputs := h.toTapInputs.steady same
  tools := ⟨h.tools.build.steady same, fun t mem => (h.tools.texts t mem).steady same⟩
  tree := h.tree.steady same
  leaf := h.leaf.steady same
  add := h.add.steady same
  base := h.base.steady same

/-- The run of such a spend `ctx` with the script flags `flags`. One opcode may take `fee` bytes
from the heap, and it needs `need` bytes of the stack. -/
def leafRun (p : Permissions) (lib : Library) (H : GoHeap) (d call extra most : Nat)
    (flags : Script.Flags) (ctx : SpendContext) (annex : Option (List UInt8)) (pl : Place)
    (S : Scripts) (fee need : Nat) : Job :=
  { tapJob p H flags ctx pl S fee need with
    extra := LeafInputs p lib H d call extra most ctx annex pl S
    steady := fun _ _ _ _ h same => h.steady same }

end BtcLean.Impl.ISA.X86.WitnessTree
