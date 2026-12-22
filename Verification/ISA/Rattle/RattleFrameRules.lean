import RattleStackRegisters
import RattleCoreRegister
import RattleRelativeCompare

/-!
  # The guard, frame and stack operations of the Go encoding checker

  The stack guard reads one word through the live goroutine pointer.
  The caller's stack and register contents determine every operand.
  The check for PUSH and POP applies to the actual slot accessed.

  Checked claims:
  * Both CMP operand orders read one permitted 64-bit location.
  * A RIP-relative immediate comparison checks a four-byte field.
  * Each matched frame operation preserves the agreed instruction state.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}

/-- In addition to ordinary memory operands and RET, check the
slot accessed by each push, pop and call. -/
def SpendAligned (op : Instruction) (n : Nat) (s : State) : Prop :=
  Aligned op n s ∧ match op with
    | .push _ | .call _ => (s.regs 4 - 8).toNat % 8 = 0
    | .pop _ => (s.regs 4).toNat % 8 = 0
    | _ => True

private theorem compare_memory {seg : Seg} {b : Gpr} {ix : Option Index} {d : Word}
    (left : Gpr) (ls : left.number < 16) (low : LowAddress b ix)
    (ds : seg = .ds ∨ seg = .ss) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.cmp true (.reg left.number) (memOperand b ix d)))
    (aligned : Aligned (.cmp true (.reg left.number) (memOperand b ix d)) n s)
    (exec : execute (.cmp true (.reg left.number) (memOperand b ix d)) n s = some t) :
    Corresponds p s t r cpu
      (.arithmetic (.cmp .b64 (.reg (.low left) (.mem (memAddress seg b ix d))))) n := by
  let a := memOffset s b ix d
  let v := readLE s.mem a 8
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, flags := .compare true (s.regs left.number) v } = some t at exec
  rw [← same _ ls] at exec
  cases Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have span : UserSpan p.readable a 8 := allow.2
  have read := read_operand (r := u) (s := s) (d := d)
    ⟨cpu, r⟩ .b64 same low flat ds (.inr rfl) span aligned.2
  have events := read.bind
    (fun x => Sem.setFlags (compareFlags (r.gpr.get left) x.1) ⟨cpu, r⟩ x.2)
  exact ⟨_, .read span (.inr rfl) aligned.2 events .ret, congrArg (· + BitVec.ofNat 64 n) pc,
    same, flat, rfl, compare_test true _ _ _⟩

private theorem compare_field {seg : Seg} {b : Gpr} {ix : Option Index} {d v : Word}
    (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.cmp true (memOperand b ix d) (.imm v)))
    (aligned : Aligned (.cmp true (memOperand b ix d) (.imm v)) n s)
    (exec : execute (.cmp true (memOperand b ix d) (.imm v)) n s = some t) :
    Corresponds p s t r cpu
      (.arithmetic (.cmp .b64 (.mem (memAddress seg b ix d) (.imm v)))) n := by
  let a := memOffset s b ix d
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, flags := .compare true (readLE s.mem a 8) v } = some t at exec
  cases Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have span : UserSpan p.readable a 8 := allow.1
  have read := read_operand (r := u) (s := s) (d := d)
    ⟨cpu, r⟩ .b64 same low flat ds (.inr rfl) span aligned.1
  have events := read.bind (fun x => Sem.setFlags (compareFlags x.1 v) ⟨cpu, r⟩ x.2)
  exact ⟨_, .read span (.inr rfl) aligned.1 events .ret, congrArg (· + BitVec.ofNat 64 n) pc,
    same, flat, rfl, compare_test true _ _ _⟩

/-- Check the register moves, memory guards and stack transfers of
a Go function's frame setup and release. -/
def frameOK (op : Instruction) : Instr → Bool
  | .stack (.push .b64 (.reg (.low a))) =>
    decide (a.number < 16 ∧ op = .push a.number)
  | .stack (.pop .b64 (.reg (.low a))) =>
    decide (a.number < 16 ∧ op = .pop a.number)
  | .move (.mov .b64 (.reg (.low a) (.reg (.low b)))) =>
    decide (a.number < 16 ∧ b.number < 16 ∧ op = .mov true (.reg a.number) (.reg b.number))
  | .arithmetic (.cmp .b64 (.reg (.low a) (.mem ⟨seg, .regs (some b) ix, d, .b64⟩))) =>
    sharedAddress seg b ix &&
      decide (a.number < 16 ∧ op = .cmp true (.reg a.number) (memOperand b ix d))
  | .arithmetic (.cmp .b64 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩ (.imm v))) =>
    sharedAddress seg b ix && decide (op = .cmp true (memOperand b ix d) (.imm v))
  | .arithmetic (.cmp .b32 (.mem ⟨seg, .rip, d, .b64⟩ (.imm v))) =>
    decide ((seg = .ds ∨ seg = .ss) ∧ op = .cmp false (.rip d) (.imm (v.signExtend 64)))
  | _ => false

/-- Each frame instruction reads and writes only its permitted slots
and produces the linked machine's registers, RIP and observed flags. -/
theorem frameOK_sound {op : Instruction} {i : Instr}
    (valid : frameOK op i = true) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r) (allow : Allowed p s n op)
    (aligned : SpendAligned op n s) (exec : execute op n s = some t) :
    Corresponds p s t r cpu i n := by
  unfold frameOK at valid
  split at valid
  · obtain ⟨low, rfl⟩ := of_decide_eq_true valid
    exact register_push _ low same flags pc flat allow aligned.2 exec
  · obtain ⟨_, rfl⟩ := of_decide_eq_true valid
    exact register_pop _ same flags pc flat allow aligned.2 exec
  · rename_i a b
    obtain ⟨_, low, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      regs := put s.regs a.number (s.regs b.number) } = some t at exec
    rw [← same _ low] at exec
    cases Option.some.inj exec
    exact ⟨_, .ret, congrArg (· + BitVec.ofNat 64 n) pc, same.put a _, flat, rfl, flags⟩
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨ls, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact compare_memory _ ls addr ds same pc flat allow aligned.1 exec
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain rfl := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact compare_field addr ds same pc flat allow aligned.1 exec
  · obtain ⟨ds, rfl⟩ := of_decide_eq_true valid
    exact compare_relative _ ds same pc flat allow aligned.1 exec
  · contradiction

#assert_axioms frameOK_sound

end BtcLean.Impl.ISA.X86.Rattle
