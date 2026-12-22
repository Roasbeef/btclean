import RattleIntegerFlags

/-!
  # Integer operations for signature checks and sized delete

  The signature checker uses full-word zero tests, byte masks and a
  byte tag comparison. The release code subtracts the array start
  from the allocation limit. These instructions have no memory events.

  Checked claims:
  * The two decoders identify the same register widths and immediates.
  * Every resolution of the auxiliary flag produces the tracked tests.
  * Register subtraction writes the full difference and comparison flags.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- Compare the decoded low-register arithmetic with the linked operation. -/
def integerOK (op : Instruction) : Instr → Bool
  | .arithmetic (.test .b64 (.reg (.low a)) (.reg (.low b))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .test true (.reg a.number) (.reg b.number))
  | .arithmetic (.test .b8 (.reg (.low a)) (.imm x)) =>
    decide (a.number < 16 ∧ op = .testRegMask a.number false x)
  | .arithmetic (.test .b8 (.reg (.low a)) (.reg (.low b))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .testByte (.reg a.number) b.number)
  | .arithmetic (.cmp .b8 (.reg (.low a) (.imm x))) =>
    decide (a.number < 16 ∧ op = .cmpByte (.reg a.number) x)
  | .arithmetic (.alu .sub .b64 (.inPlace (.reg (.low a) (.reg (.low b)))) .set) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .sub true (.reg a.number) (.reg b.number))
  | _ => false

/-- For all choices of any undefined flags, the tested operations
produce the linked result registers and observable branch conditions. -/
theorem integerOK_sound {op : Instruction} {i : Instr}
    (valid : integerOK op i = true) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r) (exec : execute op n s = some t) :
    Handles p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  unfold integerOK at valid
  split at valid
  · rename_i a b
    obtain ⟨ha, hb, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .logic true (s.regs a.number &&& s.regs b.number) } = some t at exec
    rw [← same _ ha, ← same _ hb] at exec
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    · exact .done ⟨_, .ret, rfl, fall, same, flat, logic_word _ _ rfl rfl rfl rfl⟩
    · exact .any fun _ _ =>
        .done ⟨_, .ret, rfl, fall, same, flat, logic_word _ _ rfl rfl rfl rfl⟩
  · rename_i a x
    obtain ⟨ha, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .logic false (((s.regs a.number).truncate 8 &&& x).signExtend 64) } = some t at exec
    rw [← same _ ha] at exec
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    · exact .done ⟨_, .ret, rfl, fall, same, flat, logic_byte _ _ rfl rfl rfl rfl⟩
    · exact .any fun _ _ =>
        .done ⟨_, .ret, rfl, fall, same, flat, logic_byte _ _ rfl rfl rfl rfl⟩
  · rename_i a b
    obtain ⟨ha, hb, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .logic false (((s.regs a.number &&& s.regs b.number).truncate 8).signExtend 64) } =
        some t at exec
    have eq : ((r.gpr.get a) &&& r.gpr.get b).truncate 8 =
        (r.gpr.get a).truncate 8 &&& (r.gpr.get b).truncate 8 := BitVec.setWidth_and
    rw [← same _ ha, ← same _ hb, eq] at exec
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    · exact .done ⟨_, .ret, rfl, fall, same, flat, logic_byte _ _ rfl rfl rfl rfl⟩
    · exact .any fun _ _ =>
        .done ⟨_, .ret, rfl, fall, same, flat, logic_byte _ _ rfl rfl rfl rfl⟩
  · rename_i a x
    obtain ⟨ha, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .compare true (s.regs a.number <<< 56) (x.zeroExtend 64 <<< 56) } = some t at exec
    rw [← same _ ha, high_low_byte] at exec
    cases Option.some.inj exec
    exact .done ⟨_, .ret, rfl, fall, same, flat, byte_compare _ _ _⟩
  · rename_i a b
    obtain ⟨ha, hb, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .compare true (s.regs a.number) (s.regs b.number),
      regs := put s.regs a.number (s.regs a.number - s.regs b.number) } = some t at exec
    rw [← same _ ha, ← same _ hb] at exec
    cases Option.some.inj exec
    exact .done ⟨_, .ret, rfl, fall, same.put a _, flat, compare_test true _ _ _⟩
  · contradiction

#assert_axioms integerOK_sound

end BtcLean.Impl.ISA.X86.Rattle
