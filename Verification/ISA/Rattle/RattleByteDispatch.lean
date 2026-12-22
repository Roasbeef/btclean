import RattleByteFlags
import RattleByteAccess

/-!
  # Byte comparisons and zero extension in a signature reader

  Both instructions issue one byte read through a checked DS or SS
  operand. CMP sets the observable flags. MOVZX writes the destination
  with all 56 high bits zero, including for a 32-bit destination.

  Checked claims:
  * Each accepted dispatch issues one read and keeps memory unchanged.
  * The low GPRs, instruction pointer and observed flags match the
    result of the linked machine. All other controls remain fixed.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}
  {seg : Seg} {b : Gpr} {ix : Option Index} {d : Word}

/-- A completed dispatch reads exactly one permitted byte and leaves
the memory and control fields intact. -/
def ByteDispatch (p : RV64.Permissions) (s t : State) (r : Regs) (cpu : CpuModel)
    (i : Instr) (n : Nat) : Prop :=
  ∃ q a, UserSpan p.readable a 1 ∧
    ReadsAt (i.dispatch ⟨cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 n })
      s.mem a 1 (.ret ((), q)) ∧
    t.mem = s.mem ∧ Controls r q ∧ q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags

private theorem cmp_byte (imm : Byte) (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss)
    (same : SameGprs s r) (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.cmpByte (memOperand b ix d) imm))
    (exec : execute (.cmpByte (memOperand b ix d) imm) n s = some t) :
    ByteDispatch p s t r cpu
      (.arithmetic (.cmp .b8 (.mem (memAddress seg b ix d) (.imm imm)))) n := by
  let a := memOffset s b ix d
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, flags := .compare true (readLE s.mem a 1 <<< 56) (imm.zeroExtend 64 <<< 56) } = some t at exec
  rw [readByte] at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  let q := { u with flags := compareFlags (s.mem a) imm r.flags }
  have span : UserSpan p.readable a 1 := allow
  have read := read_byte_operand (r := u) (s := s) (d := d) ⟨cpu, r⟩ same low flat ds span
  have events := read.bind (fun x => Sem.setFlags (compareFlags x.1 imm) ⟨cpu, r⟩ x.2)
  exact ⟨q, a, span, events, rfl, rfl, congrArg (· + BitVec.ofNat 64 n) pc,
    same, flat, byte_compare _ _ _⟩

private def extendByte (wide : Bool) (dst : Gpr) (a : Address) : Instr :=
  .move (.extend .unsigned (if wide then .b64 else .b32) dst .b8 (.mem a))

private theorem load_byte (wide : Bool) (dst : Gpr)
    (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss)
    (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.movzx 1 dst.number (memOperand b ix d)))
    (exec : execute (.movzx 1 dst.number (memOperand b ix d)) n s = some t) :
    ByteDispatch p s t r cpu (extendByte wide dst (memAddress seg b ix d)) n := by
  let a := memOffset s b ix d
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, regs := put s.regs dst.number (readLE s.mem a 1) } = some t at exec
  rw [readByte] at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  let v := (s.mem a).zeroExtend 64
  have span : UserSpan p.readable a 1 := allow
  have read := read_byte_operand (r := u) (s := s) (d := d) ⟨cpu, r⟩ same low flat ds span
  refine ⟨{ u with gpr := r.gpr.set dst v }, a, span, ?_, rfl, rfl,
    congrArg (· + BitVec.ofNat 64 n) pc, same.put dst v, flat, flags⟩
  cases wide
  · have eq : Bits.zext 64 (Bits.zext 32 (s.mem a)) = v := by
      simp [v, Bits.zext]
    rw [← eq]
    exact read.bind (fun x => writeGpr .b32 dst (Bits.zext 32 x.1) ⟨cpu, r⟩ x.2)
  · exact read.bind (fun x => writeGpr .b64 dst (Bits.zext 64 x.1) ⟨cpu, r⟩ x.2)

/-- Check both operand decodings, including displacement and index scale.
Only an unsigned byte load or a byte comparison can pass this check. -/
def byteOK (op : Instruction) : Instr → Bool
  | .arithmetic (.cmp .b8 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩ (.imm x))) =>
    sharedAddress seg b ix && decide (op = .cmpByte (memOperand b ix d) x)
  | .move (.extend .unsigned .b32 dst .b8 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩))
  | .move (.extend .unsigned .b64 dst .b8 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩)) =>
    sharedAddress seg b ix &&
      decide (dst.number < 16 ∧ op = .movzx 1 dst.number (memOperand b ix d))
  | _ => false

/-- Every checked byte rule uses only the single permitted byte and
reaches the same observable integer state as the linked step. -/
theorem byteOK_sound {op : Instruction} {i : Instr}
    (valid : byteOK op i = true) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r) (allow : Allowed p s n op)
    (exec : execute op n s = some t) : ByteDispatch p s t r cpu i n := by
  unfold byteOK at valid
  split at valid
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain rfl := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact cmp_byte _ addr ds same pc flat allow exec
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact load_byte false _ addr ds same flags pc flat allow exec
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact load_byte true _ addr ds same flags pc flat allow exec
  · contradiction

#assert_axioms byteOK_sound

end BtcLean.Impl.ISA.X86.Rattle
