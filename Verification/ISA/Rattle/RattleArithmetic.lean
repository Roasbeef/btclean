import RattleRegisterMove

/-!
  # Register arithmetic in the linked finality code

  The small machine keeps only the flags that subsequent instructions
  can test. For addition, this is the carry out of the most significant
  bit. An increment discards all tracked flags.

  Checked claims:
  * The model and the small machine agree on unsigned carry for addition.
  * Each matched register comparison, increment and addition has the
    same observable result for every starting register file.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- The carry computed from the high operand and result bits detects wraparound. -/
theorem add_carry (a b : Word) (f : _root_.X86.Flags) :
    (addFlags a b (a+b) f).cf = decide ((a+b).toNat < a.toNat) := by
  have top := BitVec.getLsbD_add_add_bool (by decide : 63 < 64) a b false
  rw [show (BitVec.ofBool false).setWidth 64 = 0#64 by rfl, BitVec.add_zero] at top
  have wrap : BitVec.carry (63 + 1) a b false = decide ((a+b).toNat < a.toNat) := by
    rw [BitVec.carry_width, BitVec.toNat_add]
    have ha := a.isLt
    have hb := b.isLt
    simp only [Bool.toNat_false, Nat.add_zero]
    exact decide_eq_decide.mpr (by omega)
  rw [← wrap, BitVec.carry_succ]
  simp only [addFlags, Bits.msb, Bits.bit,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  rw [top]
  cases a.getLsbD 63 <;> cases b.getLsbD 63 <;> cases BitVec.carry 63 a b false <;> decide

/-- No successful branch can observe an untracked flag. -/
theorem unknown_flags (f : _root_.X86.Flags) : SameFlags .unknown f := by
  intro c take h
  cases c <;> contradiction

/-- Carry is the only available observation immediately after ADD or BT. -/
theorem carry_flags (c : Bool) (f : _root_.X86.Flags) (eq : f.cf = c) :
    SameFlags (.bit c) f := by
  subst c
  intro cc take ok
  cases cc <;> first | contradiction | exact Option.some.inj ok

/-- The instruction pair uses the same operands at the same width. -/
def arithmeticOK (op : Instruction) : Instr → Bool
  | .arithmetic (.cmp .b64 (.reg (.low a) (.reg (.low b)))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .cmp true (.reg a.number) (.reg b.number))
  | .arithmetic (.cmp .b32 (.reg (.low a) (.imm x))) =>
    decide (a.number < 16 ∧ op = .cmp false (.reg a.number) (.imm (x.signExtend 64)))
  | .arithmetic (.unary .inc .b64 (.inPlace (.reg (.low d))) .set) =>
    decide (d.number < 16 ∧ op = .inc true (.reg d.number))
  | .arithmetic (.alu .add .b64 (.inPlace (.reg (.low d) (.reg (.low a)))) .set) =>
    decide (d.number < 16 ∧ a.number < 16 ∧ op = .add true (.reg d.number) (.reg a.number))
  | _ => false

/-- Accepted comparisons, additions and increments dispatch to the same
register values, next address and every defined condition test. -/
theorem arithmeticOK_sound {op : Instruction} {i : Instr}
    (valid : arithmeticOK op i = true) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r) (exec : execute op n s = some t) :
    Corresponds p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  unfold arithmeticOK at valid
  split at valid
  · rename_i a b
    obtain ⟨ha, hb, rfl⟩ := of_decide_eq_true valid
    cases Option.some.inj exec
    refine ⟨_, .ret, fall, same, flat, rfl, ?_⟩
    change SameFlags (.compare true (s.regs a.number) (s.regs b.number)) _
    rw [← same _ ha, ← same _ hb]
    exact compare_test true _ _ _
  · rename_i a x
    obtain ⟨ha, rfl⟩ := of_decide_eq_true valid
    cases Option.some.inj exec
    refine ⟨_, .ret, fall, same, flat, rfl, ?_⟩
    change SameFlags (.compare false (s.regs a.number) (x.signExtend 64)) _
    rw [← same _ ha]
    have h : SameFlags (.compare false (r.gpr.get a) (x.signExtend 64))
        (compareFlags (narrow false (r.gpr.get a)) (narrow false (x.signExtend 64)) r.flags) :=
      compare_test false _ _ _
    rw [narrow_sign] at h
    exact h
  · rename_i d
    obtain ⟨hd, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n, flags := .unknown,
      regs := put s.regs d.number (s.regs d.number + 1) } = some t at exec
    rw [← same _ hd] at exec
    cases Option.some.inj exec
    exact ⟨_, .ret, fall, same.put d _, flat, rfl, unknown_flags _⟩
  · rename_i d a
    obtain ⟨hd, ha, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .bit (decide ((s.regs d.number + s.regs a.number).toNat < (s.regs d.number).toNat)),
      regs := put s.regs d.number (s.regs d.number + s.regs a.number) } = some t at exec
    rw [← same _ hd, ← same _ ha] at exec
    cases Option.some.inj exec
    exact ⟨_, .ret, fall, same.put d _, flat, rfl, carry_flags _ _ (add_carry _ _ _)⟩
  · contradiction

#assert_axioms add_carry
#assert_axioms arithmeticOK_sound

end BtcLean.Impl.ISA.X86.Rattle
