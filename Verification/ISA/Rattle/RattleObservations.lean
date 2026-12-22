import RattleArithmetic
import RattleResolves

/-!
  # Observations after a choice of undefined flags

  The model can produce its own deterministic bits or request arbitrary
  bits when the instruction leaves flags undefined. In both cases
  require every observation available in the small machine to agree.

  Checked claims:
  * A deterministic execution is also a universal execution.
  * Only the defined flags are needed for logical and shift tests.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- Every local choice is compatible with the same small-machine step. -/
def Handles (p : RV64.Permissions) (s t : State) (r : Regs) (cpu : CpuModel)
    (i : Instr) (n : Nat) : Prop :=
  Resolves (fun tree => ∃ q, Effects p s.mem tree t.mem q ∧ Controls r q ∧
      q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags)
    (i.dispatch ⟨cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 n })

/-- A dispatch with explicit memory effects and no local choices is covered directly. -/
theorem Corresponds.handles {i : Instr} (h : Corresponds p s t r cpu i n) :
    Handles p s t r cpu i n := by
  obtain ⟨q, eff, pc, regs, mode, keep, flags⟩ := h
  exact .done ⟨q, eff, keep, pc, regs, mode, flags⟩

/-- A shift by a nonzero count exposes the zero predicate. -/
theorem shift_flags (x : Word) (f : _root_.X86.Flags) (eq : f.zf = (x == 0)) :
    SameFlags (.shift x) f := by
  intro c take test
  cases c <;> first | contradiction | (rw [← Option.some.inj test]; simp [Cond.holds, eq])

/-- After a 32-bit logical operation the defined tests need only
the zero and sign predicates and cleared carry and overflow. -/
theorem logic_flags (x : Word) (f : _root_.X86.Flags) (cf : f.cf = false)
    (zf : f.zf = (x.truncate 32 == 0)) (sf : f.sf = Bits.msb (x.truncate 32))
    (ofl : f.of = false) : SameFlags (.logic false x) f := by
  have sign : f.sf = decide (signedValue false x < 0) := by
    change f.sf = decide ((x.truncate 32).toInt < 0)
    rw [← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]
    exact sf
  have z : f.zf = decide (signedValue false x = 0) := by
    rw [zf]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    change _ ↔ (x.truncate 32).toInt = (0#32).toInt
    rw [BitVec.toInt_inj]
    rfl
  have resized : (resize false x == 0) = decide (signedValue false x = 0) := by
    rw [← z, zf]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj (n := 32)]
    change ((x.truncate 32).setWidth 64).toNat = 0 ↔ (x.truncate 32).toNat = 0
    rw [BitVec.toNat_setWidth_of_le (by decide)]
  intro c take step
  cases c <;>
    simp only [Flags.test, Flags.below, Flags.zero, Flags.sign, Encode.condCode,
      Option.map_some, bind, Option.bind, pure, Option.some.injEq, resized] at step <;>
    first | contradiction | (subst take; simp only [Cond.holds, cf, ofl, z, sign])
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp <;> omega

#assert_axioms Corresponds.handles
#assert_axioms shift_flags
#assert_axioms logic_flags

end BtcLean.Impl.ISA.X86.Rattle
