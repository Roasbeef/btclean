import RattleObservations

/-!
  # Bit test and logical shift in the time comparison

  The immediate bit test supplies one carry bit. The right shift
  supplies a zero test and the new register value. Neither operation
  depends on the particular values assigned to undefined flags.

  Checked claims:
  * Every permitted response to both instructions preserves all observations.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- Match the immediate bit index and nonzero shift count used by the time conversion. -/
def bitsOK (op : Instruction) : Instr → Bool
  | .bitOps (.bt .b64 (.reg (.low a)) (.imm bit)) =>
    decide (a.number < 16 ∧ bit = 63 ∧ op = .bt a.number 63)
  | .shift (.shift .shr .b64 (.inPlace (.reg (.low a))) (.imm count) .set) =>
    decide (a.number < 16 ∧ count = 31 ∧ op = .shr (.reg a.number) 31)
  | _ => false

/-- Every dispatch of a matched BT or SHR agrees on the tracked bit or
shift result, including each possible value of the other flags. -/
theorem bitsOK_sound {op : Instruction} {i : Instr}
    (valid : bitsOK op i = true) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r) (exec : execute op n s = some t) :
    Handles p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  unfold bitsOK at valid
  split at valid
  · rename_i a bit
    obtain ⟨ha, rfl, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n, flags := .bit ((s.regs a.number).getLsbD 63) } =
        some t at exec
    rw [← same _ ha] at exec
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    case' true =>
      refine .any fun _ _ => .any fun _ _ => .any fun _ _ => .any fun _ _ => ?_
    all_goals
      refine .choice ?_
      intro loose
      cases loose
      · exact .done ⟨_, .ret, rfl, fall, same, flat, carry_flags _ _ rfl⟩
      · exact .any fun _ _ => .done ⟨_, .ret, rfl, fall, same, flat, carry_flags _ _ rfl⟩
  · rename_i a k
    obtain ⟨ha, rfl, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      regs := put s.regs a.number (s.regs a.number >>> 31),
      flags := .shift (s.regs a.number >>> 31) } = some t at exec
    rw [← same _ ha] at exec
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    · exact .done ⟨_, .ret, rfl, fall, same.put a _, flat, shift_flags _ _ rfl⟩
    · exact .any fun _ _ => .any fun _ _ =>
        .done ⟨_, .ret, rfl, fall, same.put a _, flat, shift_flags _ _ rfl⟩
  · contradiction

#assert_axioms bitsOK_sound

end BtcLean.Impl.ISA.X86.Rattle
