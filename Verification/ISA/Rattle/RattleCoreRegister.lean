import RattleStep

/-!
  # Register operations in the Core finality helper

  The conditional move may omit its source read when the condition
  fails. Both choices write the old value of the destination. The
  32-bit register move clears the high half of its destination.

  Checked claims:
  * ENDBR64, register moves and immediate arithmetic agree on
    control state, registers and observed flags.
  * Conditional moves agree for every allowed read choice.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

private theorem landing (e : Sem.Env) (mode : Ordinary r) :
    (Instr.cet .endbr64).dispatch e r = .ret ((), r) := by
  change (do Sem.when (← Sem.regs).in64BitMode (Sem.setTracker .idle)) e r = _
  have reg : Sem.regs e r = .ret (r, r) := rfl
  rw [bind_ret _ reg, Regs.in64BitMode, mode.flat.1]
  change Sem.setTracker .idle e r = _
  unfold Sem.setTracker
  rw [bind_ret _ reg, mode.tracking]
  rfl

private theorem conditional (c : Cond) (dst src : Gpr) (take : Bool)
    (e : Sem.Env) (r : Regs) (test : c.holds r.flags = take) :
    (Instr.move (.cmovcc c .b64 (.inPlace dst) (.reg (.low src)))).dispatch e r =
      if take then .ret ((), { r with gpr := r.gpr.set dst (r.gpr.get src) })
      else .ask (.choice .cmovSkipsLoad) fun _ =>
        .ret ((), { r with gpr := r.gpr.set dst (r.gpr.get dst) }) := by
  change (do
    let taken := c.holds (← Sem.regs).flags
    let skip ← if taken then pure false else Sem.shows .cmovSkipsLoad
    let old ← readGpr .b64 dst
    let new ← if skip then pure old else readGpr .b64 src
    writeGpr .b64 dst (if taken then new else old)) e r = _
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), test]
  cases take
  · change Prog.ask (.choice .cmovSkipsLoad) _ = Prog.ask (.choice .cmovSkipsLoad) _
    congr 1
    funext b
    cases b <;> rfl
  · rfl

private theorem same_write (same : SameGprs s r) (d : Gpr) :
    SameGprs s { r with gpr := r.gpr.set d (r.gpr.get d) } := by
  intro g low
  change (r.gpr.set d _).get g = _
  rw [Table.get_set]
  by_cases eq : g = d
  · subst g
    simp [same d low]
  · simpa [eq, Ne.symm eq] using same g low

private theorem cmov {c : Cond} {a b : Gpr}
    (low : b.number < 16) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (quiet : Ordinary r)
    (done : execute (.cmov (Encode.condCode c) a.number (.reg b.number)) n s = some t) :
    Handles p s t r cpu (.move (.cmovcc c .b64 (.inPlace a) (.reg (.low b)))) n := by
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  obtain ⟨take, test, step⟩ := Option.bind_eq_some_iff.mp done
  have cond := flags c take test
  unfold Handles
  rw [conditional c a b take _ u cond]
  cases take
  · cases Option.some.inj step
    exact .choice fun _ => .done ⟨_, .ret, rfl, fall, same_write same a, quiet.flat, flags⟩
  · change some { s with
      pc := s.pc + BitVec.ofNat 64 n, regs := put s.regs a.number (s.regs b.number) } = some t at step
    rw [← same _ low] at step
    cases Option.some.inj step
    exact .done ⟨_, .ret, rfl, fall, same.put a _, quiet.flat, flags⟩

/-- Register forms used by the C++ prologue and the choice of cutoff. -/
def coreRegOK (op : Instruction) : Instr → Bool
  | .cet .endbr64 => decide (op = .endbr64)
  | .move (.mov .b32 (.reg (.low a) (.reg (.low b)))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .mov false (.reg a.number) (.reg b.number))
  | .move (.cmovcc c .b64 (.inPlace a) (.reg (.low b))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧
      op = .cmov (Encode.condCode c) a.number (.reg b.number))
  | .arithmetic (.alu .add .b64 (.inPlace (.reg (.low a) (.imm v))) .set) =>
    decide (a.number < 16 ∧ op = .add true (.reg a.number) (.imm v))
  | .arithmetic (.alu .sub .b64 (.inPlace (.reg (.low a) (.imm v))) .set) =>
    decide (a.number < 16 ∧ op = .sub true (.reg a.number) (.imm v))
  | _ => false

/-- Each matched instruction agrees on every possible local result,
including either read choice for a conditional move. -/
theorem coreRegOK_sound {op : Instruction} {i : Instr}
    (valid : coreRegOK op i = true) (same : SameGprs s r)
    (flags : SameFlags s.flags r.flags) (pc : r.rip = s.pc) (quiet : Ordinary r)
    (exec : execute op n s = some t) : Handles p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  unfold coreRegOK at valid
  split at valid
  · cases of_decide_eq_true valid
    cases Option.some.inj exec
    unfold Handles
    have mode : Ordinary { r with rip := r.rip + BitVec.ofNat 64 n } :=
      Controls.ordinary (r := r) rfl quiet
    rw [landing _ mode]
    exact .done ⟨_, .ret, rfl, fall, same, quiet.flat, flags⟩
  · rename_i a b
    obtain ⟨_, low, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      regs := put s.regs a.number (resize false (s.regs b.number)) } = some t at exec
    rw [← same _ low] at exec
    cases Option.some.inj exec
    exact .done ⟨_, .ret, rfl, fall, same.put a _, quiet.flat, flags⟩
  · obtain ⟨_, low, rfl⟩ := of_decide_eq_true valid
    exact cmov low same flags pc quiet exec
  · rename_i a v
    obtain ⟨low, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .bit (decide ((s.regs a.number + v).toNat < (s.regs a.number).toNat)),
      regs := put s.regs a.number (s.regs a.number + v) } = some t at exec
    rw [← same _ low] at exec
    cases Option.some.inj exec
    exact .done ⟨_, .ret, rfl, fall, same.put a _, quiet.flat, carry_flags _ _ (add_carry _ _ _)⟩
  · rename_i a v
    obtain ⟨low, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      flags := .compare true (s.regs a.number) v,
      regs := put s.regs a.number (s.regs a.number - v) } = some t at exec
    rw [← same _ low] at exec
    cases Option.some.inj exec
    exact .done ⟨_, .ret, rfl, fall, same.put a _, quiet.flat, compare_test true _ _ _⟩
  · contradiction

#assert_axioms coreRegOK_sound

end BtcLean.Impl.ISA.X86.Rattle
