import BtcLean.Impl.ISA.X86.VerifySavedSpend
import BtcLean.Impl.ISA.X86.VerifyWitnessAgreement
import BtcLean.Impl.ISA.Spend.SavedExample

/-!
  # The x86-64 saved-stack example's memory and registers

  Point scriptSig at the existing OP_1 object and scriptPubKey
  at the existing empty prevector. The caller enables only P2SH.
  The saved header and its payload occupy two more heap slots.

  Checked claims:
  * The 24-byte allocation and its one-byte payload are fresh and
    separate from the original stack and caller.
  * The nested allocator's scratch range below the verifier's
    shared return slot is outside both copy calls' live sets.
-/

namespace BtcLean.Impl.ISA.X86.VerifySavedWitness

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (interval)
open VerifyWitness (permissions live sp readable writable)
open Verify (sourceLive vectorLive betweenCalls)

/-- Swap the two script arguments and enable the P2SH bit, keeping
all other SysV arguments and caller saves unchanged. -/
def regs : Nat → Word
  | 7 => VerifyWitness.regs 6
  | 6 => VerifyWitness.regs 7
  | 1 => 1
  | j => VerifyWitness.regs j

/-- The saved vector occupies the next fresh, aligned heap slot. -/
theorem vector : StackMove.Allocation (sourceLive live 0x5500 0x5600) permissions 0x5700 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lower upper
  change 0x5700 ≤ x.toNat at lower
  change x.toNat < 0x5700 + 24 at upper
  rintro ((outside | rfl) | element)
  · unfold live at outside
    omega
  · exact (by decide : ¬0x5700 ≤ (0x5500 : Word).toNat) lower
  · rw [BitVec.toNat_sub] at element
    change (2 ^ 64 - 0x5600 + x.toNat) % 2 ^ 64 < 24 at element
    omega

/-- The saved payload is writable at a fourth distinct address. -/
theorem payload :
    Number.Allocation (vectorLive live 0x5500 0x5600 0x5700) permissions 0x5800 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩, writable (by decide) (by decide),
    by decide, by decide, fun _ h => by omega⟩
  apply interval (by decide)
  intro x lower upper
  have eq : x = 0x5800 := by
    apply BitVec.eq_of_toNat_eq
    omega
  subst x
  unfold vectorLive sourceLive Verify.withElement Eval.Numeric.owned live
  decide

/-- Both copy requests allow the nested operator new to reuse the
sixteen bytes below its return word. -/
theorem scratch :
    Span (fun x => ¬betweenCalls (sourceLive live 0x5500 0x5600) sp x)
      (sp + 1848#64) 16 ∧
    Span (fun x => ¬betweenCalls (vectorLive live 0x5500 0x5600 0x5700) sp x)
      (sp + 1848#64) 16 := by
  constructor
  all_goals
    refine ⟨by decide, ?_⟩
    rintro i hi ⟨_, h⟩
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
    omega

end BtcLean.Impl.ISA.X86.VerifySavedWitness
