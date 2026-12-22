import BtcLean.Impl.ISA.X86.Access
import Tests.AxiomCommand
import X86.Insn.Instr

/-!
  # Shared state for x86 dispatch

  The code uses the original sixteen general registers in a flat
  user address space. Rattle's additional general registers are
  independent of btclean's vector register storage.

  Checked claims:
  * Writing the same word to a general register preserves agreement.
  * A permitted user address is canonical for both paging widths.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The processor is in 64-bit user mode without tag masking or LASS. -/
def Flat (r : Regs) : Prop :=
  r.mode = .long64 ∧ r.inUserMode = true ∧ r.ignoresTags = false ∧ r.cr4.lass = false

/-- RAX through R15 have the same values in both machines. -/
def SameGprs (s : State) (r : Regs) : Prop :=
  ∀ g : Gpr, g.number < 16 → r.gpr.get g = s.regs g.number

/-- A common register update leaves all sixteen registers in agreement. -/
theorem SameGprs.put {s : State} {r : Regs} (h : SameGprs s r) (d : Gpr) (v : Word) :
    SameGprs { s with regs := X86.put s.regs d.number v }
      { r with gpr := r.gpr.set d v } := by
  intro g low
  change (r.gpr.set d v).get g = X86.put s.regs d.number v g.number
  rw [Table.get_set, put_apply, h g low]
  have inj : Function.Injective Gpr.number := by
    have left (x : Gpr) : Gpr.ofNumber x.number = x := by cases x <;> rfl
    exact Function.LeftInverse.injective left
  simp only [beq_iff_eq, inj.eq_iff]

/-- Any address below 2^47 satisfies Rattle's canonicality check. -/
theorem canonical_user (r : Regs) (a : Word) (ha : a.toNat < 2 ^ 47) :
    Segmentation.canonical r a = true := by
  unfold Segmentation.canonical canonicalAt Cr4.linearBits
  apply Bool.or_eq_true_iff.mpr
  left
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  apply Nat.div_eq_of_lt
  split <;> omega

#assert_axioms SameGprs.put
#assert_axioms canonical_user

end BtcLean.Impl.ISA.X86.Rattle
