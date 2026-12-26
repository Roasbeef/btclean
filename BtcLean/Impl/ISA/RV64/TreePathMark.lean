import BtcLean.Impl.ISA.RV64.KeyPathStore
import BtcLean.Impl.ISA.RV64.TreePathLeaf

/-!
  # verifyWitnessProgram accepts a script path before the script runs on RV64

  For an OP_SUCCESS opcode and for an unknown leaf version the function sets a
  mark in the Taproot data of the engine and returns nil. The mark tells Step
  that the spend succeeds.

  Checked claims:
  * Both branches return nil to the caller of the function.
  * They change only the byte of the mark.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm link o : Word} {m : Memory} {r : Nat → Word} {k : Nat}

/-- The two branches that set the mark. -/
def markPlaces : List Nat := [2396, 2498]

/-- The function marks the object and returns nil. -/
theorem markRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size) (place : k ∈ markPlaces)
    (safeNew : DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (new : Span p.writable o 72) (newAligned : o.toNat % 8 = 0) (apart : DisjointRead o 72 sp 424)
    (top : r 2 = sp) (engine : r 5 = vm)
    (held : readLE m (vm + 424) 8 = o) (back : readLE m sp 8 = link)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨verify + word k, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        t.mem = storeLE 1 m (o + 64) 1 := by
  have gap := apart.field 0 8 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at held gap
  have base : DataAccess p.readable sp 8 := by
    have h := Spend.rvSlot (off := 0) (n := 8) frame aligned (by decide) (by decide) (by decide)
    rwa [show sp + 0 = sp from BitVec.add_zero _] at h
  have i1 := mapped.afterStore 1 1 (safeNew.storeField 64 1 (by decide))
  have again : readLE (storeLE 1 m (o + 64#64) 1) sp 8 = link :=
    ((gap.storeField 64 1 (by decide)).read_store _ _).trans back
  simp only [BitVec.ofNat_eq_ofNat] at i1 again
  simp only [markPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · dsimp only [word]
    rv_window mapped ex
    simp only [engine, BitVec.ofNat_eq_ofNat, held]
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
      Spend.rvSlot new newAligned (by decide) (by decide) (by decide), ?_⟩
    rv_window i1 ex
    simp only [top, again]
    exact ⟨base, even, by simp⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
