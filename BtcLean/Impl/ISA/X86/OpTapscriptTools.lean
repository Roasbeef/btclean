import BtcLean.Impl.ISA.X86.OpTapscriptVerdict
import BtcLean.Impl.ISA.X86.TapscriptBuildRun
import BtcLean.Impl.ISA.X86.TapscriptDispatch

/-!
  # The code and the services of btcd's tapscript CHECKSIG on x86-64

  The opcode calls the constructor of the tapscript verifier, the verify method
  and the conversion of a script error. Their proofs need the linked code of
  these functions and contracts for the runtime and the BIP340 package.

  Checked claims:
  * The tools of the opcode contain the tools of both callees.
  * They stay valid while the inputs do, and more inputs do no harm.
-/

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The code and the services of the opcode. -/
structure OpTools (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The constructor of the Taproot verifier and the services. -/
  build : BuildTools p lib H depth I start e fee most
  /-- The opcode, both functions that it calls, and the tapscript verifier. -/
  texts : ∀ t ∈ [opText, makerText, dispatchText, scriptText, annexed true,
    (btcdAMD64ScriptPathWithVersionBase, btcdAMD64ScriptPathWithVersion)], Linked p I start t

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee most : Nat} {g : Word}
  {I J : Word → Prop} {start m : Memory} {A : StackArea}

namespace OpTools

/-- The code of the opcode. -/
theorem code (h : OpTools p lib H depth I start e fee most) : Linked p I start opText :=
  h.texts _ (.head _)

/-- The tools of the constructor. -/
theorem maker (h : OpTools p lib H depth I start e fee most) :
    MakerTools p lib H depth I start e fee most := ⟨h.build, h.texts _ (.tail _ (.head _))⟩

/-- The tools of the verify method. -/
theorem method (h : OpTools p lib H depth I start e fee most) :
    DispatchTools p lib H depth I start e fee most :=
  ⟨⟨h.build.verify, fun t mem => h.texts t (.tail _ (.tail _ (.tail _ mem)))⟩,
    h.texts _ (.tail _ (.tail _ (.head _)))⟩

/-- The tools also work with more inputs. -/
theorem widen (h : OpTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    OpTools p lib H depth (fun x => I x ∨ J x) m e fee most :=
  ⟨h.build.widen f, fun t mem => (h.texts t mem).widen f⟩

/-- The tools stay valid while the inputs do. -/
theorem now (h : OpTools p lib H depth I start e fee most) (f : GoFrame p H A g I start m) :
    OpTools p lib H depth I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

end OpTools

/-- The heap that one signature check takes at most. -/
def opCost (H : GoHeap) (fee : Nat) (ext : ScriptPathExtension) (annex : Option (List UInt8)) :
    Nat := buildCost H fee + scriptCost H fee ext annex + H.charge 24

end BtcLean.Impl.ISA.X86.OpTapscript
