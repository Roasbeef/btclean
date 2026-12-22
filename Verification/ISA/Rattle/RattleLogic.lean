import RattleObservations

/-!
  # Logical register instructions

  TEST leaves the registers alone. XOR writes the low 32 bits
  and clears the upper 32 bits. In both instructions the value
  Rattle assigns to the undefined auxiliary flag is immaterial.

  Checked claims:
  * TEST and XOR agree on the observable result for every permitted flag value.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

private theorem written_flags (x : Word) (y : BitVec 32) (eq : x.truncate 32 = y)
    (f : _root_.X86.Flags) (cf : f.cf = false) (zf : f.zf = (y == 0))
    (sf : f.sf = Bits.msb y) (ofl : f.of = false) : SameFlags (.logic false x) f := by
  subst y
  exact logic_flags _ _ cf zf sf ofl

/-- Match register operands, writeback behavior and flag effects. -/
def logicOK (op : Instruction) : Instr → Bool
  | .arithmetic (.test .b32 (.reg (.low a)) (.reg (.low b))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .test false (.reg a.number) (.reg b.number))
  | .arithmetic (.alu .xor .b32 (.inPlace (.reg (.low a) (.reg (.low b)))) .set) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .xor false (.reg a.number) (.reg b.number))
  | _ => false

/-- Both processor-specific and free choices of the auxiliary flag
produce all the condition tests defined by the small machine. -/
theorem logicOK_sound {op : Instruction} {i : Instr}
    (valid : logicOK op i = true) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r) (exec : execute op n s = some t) :
    Handles p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  unfold logicOK at valid
  split at valid
  · rename_i a b
    obtain ⟨ha, hb, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .logic false (s.regs a.number &&& s.regs b.number) } = some t at exec
    rw [← same _ ha, ← same _ hb] at exec
    have eq : ((r.gpr.get a) &&& r.gpr.get b).truncate 32 =
        (r.gpr.get a).truncate 32 &&& (r.gpr.get b).truncate 32 := BitVec.setWidth_and
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    · exact .done ⟨_, .ret, rfl, fall, same, flat, written_flags _ _ eq _ rfl rfl rfl rfl⟩
    · exact .any fun _ _ =>
        .done ⟨_, .ret, rfl, fall, same, flat, written_flags _ _ eq _ rfl rfl rfl rfl⟩
  · rename_i a b
    obtain ⟨ha, hb, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .logic false (s.regs a.number ^^^ s.regs b.number),
      regs := put s.regs a.number (resize false (s.regs a.number ^^^ s.regs b.number)) } =
        some t at exec
    rw [← same _ ha, ← same _ hb] at exec
    have eq : ((r.gpr.get a) ^^^ r.gpr.get b).truncate 32 =
        (r.gpr.get a).truncate 32 ^^^ (r.gpr.get b).truncate 32 := BitVec.setWidth_xor
    have writeEq : resize false ((r.gpr.get a) ^^^ r.gpr.get b) =
        ((r.gpr.get a).truncate 32 ^^^ (r.gpr.get b).truncate 32).zeroExtend 64 :=
      congrArg (BitVec.setWidth 64) eq
    rw [writeEq] at exec
    cases Option.some.inj exec
    unfold Handles
    refine .choice ?_
    intro free
    cases free
    · exact .done ⟨_, .ret, rfl, fall, same.put a _, flat, written_flags _ _ eq _ rfl rfl rfl rfl⟩
    · exact .any fun _ _ =>
        .done ⟨_, .ret, rfl, fall, same.put a _, flat, written_flags _ _ eq _ rfl rfl rfl rfl⟩
  · contradiction

#assert_axioms logicOK_sound

end BtcLean.Impl.ISA.X86.Rattle
