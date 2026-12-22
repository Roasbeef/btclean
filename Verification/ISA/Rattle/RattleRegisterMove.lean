import RattleEffects
import RattleMemoryMove
import RattleDecisions

/-!
  # Register moves and effective addresses

  MOV may clear the upper half of its destination. MOVSXD copies
  the sign of bit 31. LEA adds all three address terms without
  consulting memory.

  Checked claims:
  * Accepted moves and address calculations update the same register.
  * The destination width, PC and observable flags agree.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r : Regs} {cpu : CpuModel} {p : RV64.Permissions} {n : Nat}

/-- Sign extension to 64 bits preserves the original 32 low bits. -/
theorem narrow_sign (x : BitVec 32) : narrow false (x.signExtend 64) = x := by
  change (x.signExtend 64).truncate 32 = x
  ext i hi
  simp [BitVec.getElem_signExtend, hi, show i < 64 by omega]

/-- The instruction pair has matching widths, operands and low-register
numbers. An effective address can use an optional scaled index. -/
def moveOK (op : Instruction) : Instr → Bool
  | .move (.mov .b64 (.reg (.low g) (.imm v))) =>
    decide (g.number < 16 ∧ op = .mov true (.reg g.number) (.imm v))
  | .move (.mov .b32 (.reg (.low g) (.imm v))) =>
    decide (g.number < 16 ∧ op = .mov false (.reg g.number) (.imm (v.signExtend 64)))
  | .move (.extend .signed .b64 dst .b32 (.reg (.low src))) =>
    decide (dst.number < 16 ∧ src.number < 16 ∧ op = .movsxd dst.number (.reg src.number))
  | .move (.lea .b64 g ⟨seg, .regs (some b) ix, d, .b64⟩) =>
    decide ((seg = .ds ∨ seg = .ss) ∧ g.number < 16 ∧ b.number < 16 ∧
      (ix.map (·.reg.number)).getD 0 < 16 ∧ op = .lea true g.number (memOperand b ix d))
  | _ => false

private theorem address_value (seg : Seg) (b dst : Gpr) (ix : Option Index) (d : Word)
    (same : SameGprs s r) (low : LowAddress b ix) (e : Sem.Env) :
    (Instr.move (.lea .b64 dst (memAddress seg b ix d))).dispatch e r =
      .ret ((), { r with gpr := r.gpr.set dst (memOffset s b ix d) }) := by
  change (do
    let x ← effectiveAddress (memAddress seg b ix d)
    writeGpr .b64 dst (Bits.zext 64 x)) e r = _
  rw [bind_ret _ (effective_eq e seg d same low)]
  rfl

/-- Each accepted move dispatches without memory requests, reaching
the same fallthrough PC with matching GPRs and observable flags. -/
theorem moveOK_sound {op : Instruction} {i : Instr}
    (valid : moveOK op i = true) (same : SameGprs s r)
    (flags : SameFlags s.flags r.flags) (pc : r.rip = s.pc) (flat : Flat r)
    (exec : execute op n s = some t) :
    Corresponds p s t r cpu i n := by
  have fall := congrArg (· + BitVec.ofNat 64 n) pc
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  unfold moveOK at valid
  split at valid
  · rename_i g x
    obtain ⟨_, rfl⟩ := of_decide_eq_true valid
    cases Option.some.inj exec
    exact ⟨_, .ret, fall, same.put g x, flat, rfl, flags⟩
  · rename_i g x
    obtain ⟨_, rfl⟩ := of_decide_eq_true valid
    have eq : resize false (x.signExtend 64) = x.zeroExtend 64 := by
      exact congrArg (BitVec.setWidth 64) (narrow_sign x)
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n, regs := put s.regs g.number (resize false (x.signExtend 64)) } = some t at exec
    rw [eq] at exec
    cases Option.some.inj exec
    exact ⟨_, .ret, fall, same.put g _, flat, rfl, flags⟩
  · rename_i dst src
    obtain ⟨_, h, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n, regs := put s.regs dst.number (((s.regs src.number).truncate 32).signExtend 64) } =
      some t at exec
    rw [← same src h] at exec
    cases Option.some.inj exec
    exact ⟨_, .ret, fall, same.put dst _, flat, rfl, flags⟩
  · rename_i dst seg b ix d
    obtain ⟨_, _, low, idx, rfl⟩ := of_decide_eq_true valid
    have addr : LowAddress b ix := by
      refine ⟨low, ?_⟩
      intro j hj
      change ix = some j at hj
      subst ix
      exact idx
    cases Option.some.inj exec
    refine ⟨{ u with gpr := r.gpr.set dst (memOffset s b ix d) }, ?_, fall,
      same.put dst _, flat, rfl, flags⟩
    change Effects p s.mem ((Instr.move (.lea .b64 dst (memAddress seg b ix d))).dispatch
      ⟨cpu, r⟩ u) s.mem _
    rw [address_value seg b dst ix d (r := u) (s := s) same addr]
    exact .ret
  · contradiction

#assert_axioms moveOK_sound

end BtcLean.Impl.ISA.X86.Rattle
