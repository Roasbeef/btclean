import RattleBits

/-!
  # Immediate bit tests of the signature flags

  The 32-bit BT instruction masks its immediate index to five bits.
  The arithmetic flags other than carry may take arbitrary values.

  Checked claims:
  * The selected bit is the same on both machines.
  * All allowed flag choices agree on every observable test.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- The low 32 bits of a register supply the bit selected modulo 32. -/
def guardOK (op : Instruction) : Instr → Bool
  | .bitOps (.bt .b32 (.reg (.low a)) (.imm x)) =>
    decide (a.number < 16 ∧ op = .bt a.number (x.toNat % 32))
  | _ => false

private theorem selected (v : Word) (x : BitVec 32) :
    v.getLsbD (x.toNat % 32) =
      Bits.bit (v.truncate 32) ((BitVec.ofNat 64 (x.toNat % 32)).toNat % 32) := by
  have fit : x.toNat % 32 < 32 := by omega
  simp [Bits.bit, BitVec.toNat_ofNat, fit]

/-- The carry flag tracks the selected bit despite every permitted
choice of the model's undefined flags. The registers do not change. -/
theorem guardOK_sound {op : Instruction} {i : Instr}
    (valid : guardOK op i = true) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r) (exec : execute op n s = some t) :
    Handles p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  unfold guardOK at valid
  split at valid
  · rename_i a x
    obtain ⟨ha, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n, flags := .bit ((s.regs a.number).getLsbD (x.toNat % 32)) } =
        some t at exec
    rw [← same _ ha, selected] at exec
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
  · contradiction

#assert_axioms guardOK_sound

end BtcLean.Impl.ISA.X86.Rattle
