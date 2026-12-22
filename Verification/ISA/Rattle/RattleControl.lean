import RattleDecisions
import RattleEffects

/-!
  # Branch correspondence for the x86-64 helper

  A successful checked step supplies the canonicality of the actual
  target. A conditional jump needs no assumption about the unused path.

  Checked claims:
  * Every supported jump preserves observable flags and registers.
  * Taken branches issue Rattle's instruction-stream fence.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- The two decoders agree on control flow, including the full signed
displacement and the condition code of a conditional jump. -/
def controlOK (op : Instruction) : Instr → Bool
  | .move .nop => decide (op = .nop)
  | .branch (.jmp .b64 disp) => decide (op = .jmp disp.toInt)
  | .branch (.jcc c .b64 disp) => decide (op = .jcc (Encode.condCode c) disp.toInt)
  | _ => false

private theorem branch (c : Cond) (d : Word) (same : SameGprs s r)
    (flags : SameFlags s.flags r.flags) (pc : r.rip = s.pc) (flat : Flat r)
    (exec : execute (.jcc (Encode.condCode c) d.toInt) n s = some t)
    (target : t.pc.toNat < 2 ^ 47) :
    Corresponds p s t r cpu (.branch (.jcc c .b64 d)) n := by
  let after := s.pc + BitVec.ofNat 64 n
  change (do
    let take ← s.flags.test (Encode.condCode c)
    return { s with pc := if take then after + BitVec.ofInt 64 d.toInt else after }) = some t at exec
  cases result : s.flags.test (Encode.condCode c) with
  | none => rw [result] at exec; contradiction
  | some b =>
    rw [result, BitVec.ofInt_toInt] at exec
    have choice := flags c b result
    cases Option.some.inj exec
    have canon : c.holds r.flags → Segmentation.canonical r (after + d) = true := by
      intro take
      rw [← choice, take] at target
      exact canonical_user r _ target
    refine ⟨{ r with rip := if b then after + d else after }, ?_, rfl, same, flat, rfl, flags⟩
    rw [pc, dispatch_jcc c d cpu r after flat.1 canon, choice]
    cases b
    · exact .ret
    exact .fence .ret

/-- A checked NOP or relative jump has the same effect under both
semantics for any agreeing input registers and observable flags. -/
theorem controlOK_sound {op : Instruction} {i : Instr}
    (valid : controlOK op i = true) (same : SameGprs s r)
    (flags : SameFlags s.flags r.flags) (pc : r.rip = s.pc) (flat : Flat r)
    (exec : execute op n s = some t) (target : t.pc.toNat < 2 ^ 47) :
    Corresponds p s t r cpu i n := by
  unfold controlOK at valid
  split at valid
  · cases of_decide_eq_true valid
    cases Option.some.inj exec
    exact ⟨_, .ret, congrArg (· + BitVec.ofNat 64 n) pc, same, flat, rfl, flags⟩
  · rename_i d
    cases of_decide_eq_true valid
    let after := s.pc + BitVec.ofNat 64 n
    change some { s with pc := after + BitVec.ofInt 64 d.toInt } = some t at exec
    rw [show BitVec.ofInt 64 d.toInt = d from BitVec.ofInt_toInt] at exec
    cases Option.some.inj exec
    refine ⟨{ r with rip := after + d }, ?_, rfl, same, flat, rfl, flags⟩
    rw [pc]
    let u := { r with rip := after }
    change Effects p s.mem (Sem.jump (after + d) ⟨cpu, r⟩ u) s.mem _
    rw [jump_user _ u _ flat.1 (canonical_user _ _ target)]
    exact .fence .ret
  · cases of_decide_eq_true valid
    exact branch _ _ same flags pc flat exec target
  · contradiction

#assert_axioms controlOK_sound

end BtcLean.Impl.ISA.X86.Rattle
