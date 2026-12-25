import BtcLean.Impl.ISA.X86.KeyPathStore
import BtcLean.Impl.ISA.X86.TreePathLeaf

/-!
  # verifyWitnessProgram accepts a script path before the script runs on x86-64

  For an OP_SUCCESS opcode and for an unknown leaf version the function sets a
  mark in the Taproot data of the engine and returns nil. The mark tells Step
  that the spend succeeds.

  Checked claims:
  * Both branches return nil to the caller of the function.
  * They change only the byte of the mark.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (zeroAdd)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify)

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm link o fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {k : Nat}

/-- The two branches that set the mark. -/
def markPlaces : List Nat := [3234, 3362]

/-- The function marks the object and returns nil. -/
theorem markRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size) (place : k ∈ markPlaces)
    (safeNew : DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (read : UserSpan p.readable vm 440)
    (new : UserSpan p.writable o 72) (apart : DisjointRead o 72 sp 424) (top : r 4 = sp)
    (engine : r 1 = vm) (held : readLE m (vm + 424) 8 = o) (back : readLE m (sp + 384) 8 = link)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p ⟨verify + word k, r, f, m, fs⟩ fun t =>
      t.pc = link ∧ t.regs 4 = sp + 392 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧
        t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.mem = storeLE 1 m (o + 64) 1 := by
  have gap := apart.field 384 8 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at held gap back
  have i1 := mapped.afterStore 1 1 (safeNew.storeField 64 1 (by decide))
  have again : readLE (storeLE 1 m (o + 64#64) 1) (sp + 384#64) 8 = link :=
    ((gap.storeField 64 1 (by decide)).read_store _ _).trans back
  simp only [BitVec.ofNat_eq_ofNat] at i1 again
  simp only [markPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · dsimp only [word]
    x86_block mapped
    simp only [zeroAdd, engine]
    simp only [BitVec.ofNat_eq_ofNat, held]
    refine ⟨read.field 424 8 (by decide), new.field 64 1 (by decide), ?_⟩
    x86_block i1
    simp only [top]
    simp only [show (376 + 8 : Word) = 384#64 by decide, again,
      show (376 + (8 + 8) : Word) = 392#64 by decide]
    exact ⟨frame.field 376 8 (by decide), frame.field 384 8 (by decide), canonical, trivial,
      trivial⟩

end BtcLean.Impl.ISA.X86.WitnessTree
