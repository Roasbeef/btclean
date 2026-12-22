import RattleEffects
import RattleMemoryReturn

/-!
  # Agreement of user memory instructions

  Each case starts with the same instruction pointer and user-mode
  registers. After the decoder advances RIP, the actual Rattle
  dispatch runs to a finite sequence of request and response events.
  The ordinary btclean step determines the target state.

  Checked claims:
  * MOV reads or writes exactly the bytes covered by its permissions.
  * CMP uses the loaded memory word to determine each observed flag.
  * Near RET restores RIP from the saved caller address and pops its slot.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}
  {seg : Seg} {b : Gpr} {ix : Option Index} {d : Word}

private theorem load_same (wide : Bool) (dst : Gpr)
    (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss)
    (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.mov wide (.reg dst.number) (memOperand b ix d)))
    (aligned : Aligned (.mov wide (.reg dst.number) (memOperand b ix d)) n s)
    (exec : execute (.mov wide (.reg dst.number) (memOperand b ix d)) n s = some t) :
    Corresponds p s t r cpu (loadOp wide dst (memAddress seg b ix d)) n := by
  let a := memOffset s b ix d
  let v := resize wide (readLE s.mem a (dataBytes wide))
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, regs := put s.regs dst.number v } = some t at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have span : UserSpan p.readable a (dataBytes wide) := allow.1
  have events := dispatch_load (r := u) (s := s) (d := d)
    ⟨cpu, r⟩ wide dst same low flat ds span aligned.2
  have width : dataBytes wide = 4 ∨ dataBytes wide = 8 := by cases wide <;> decide
  refine ⟨{ u with gpr := r.gpr.set dst v }, .read span width aligned.2 events .ret,
    ?_, same.put dst v, flat, rfl, flags⟩
  exact congrArg (· + BitVec.ofNat 64 n) pc

private theorem store_same (src : Gpr) (ls : src.number < 16)
    (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss)
    (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.mov true (memOperand b ix d) (.reg src.number)))
    (aligned : Aligned (.mov true (memOperand b ix d) (.reg src.number)) n s)
    (exec : execute (.mov true (memOperand b ix d) (.reg src.number)) n s = some t) :
    Corresponds p s t r cpu (storeOp src (memAddress seg b ix d)) n := by
  let a := memOffset s b ix d
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, mem := storeLE 8 s.mem a (s.regs src.number) } = some t at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have span : UserSpan p.writable a 8 := allow.2
  have events := dispatch_store (r := u) (s := s) (d := d)
    ⟨cpu, r⟩ src ls same low flat ds span aligned.1
  refine ⟨u, .write span (.inr rfl) aligned.1 events .ret, ?_, same, flat, rfl, flags⟩
  exact congrArg (· + BitVec.ofNat 64 n) pc

private theorem ret_same (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (flat : Flat r) (noShadow : r.shadowActive = false) (allow : Allowed p s n .ret)
    (aligned : Aligned .ret n s) (exec : execute .ret n s = some t)
    (target : t.pc.toNat < 2 ^ 47) :
    Corresponds p s t r cpu (.branch (.ret .b64 0)) n := by
  let sp := s.regs 4
  let ip := readLE s.mem sp 8
  change some { s with pc := ip, regs := put s.regs 4 (sp + 8) } = some t at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have equal : u.gpr.get .rsp = sp := same .rsp (by decide)
  have span : UserSpan p.readable sp 8 := allow
  have events := dispatch_ret (r := u) ⟨cpu, r⟩ s.mem flat noShadow
    (equal.symm ▸ span) (by rw [equal]; exact aligned) (by rw [equal]; exact target)
  rw [equal] at events
  exact ⟨{ r with rip := ip, gpr := r.gpr.set .rsp (sp + 8) },
    .read span (.inr rfl) aligned events (.fence .ret), rfl,
    same.put .rsp (sp + 8), flat, rfl, flags⟩

private theorem cmp_same (imm : BitVec 32)
    (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss)
    (same : SameGprs s r) (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.cmp false (memOperand b ix d) (.imm (imm.signExtend 64))))
    (aligned : Aligned (.cmp false (memOperand b ix d) (.imm (imm.signExtend 64))) n s)
    (exec : execute (.cmp false (memOperand b ix d) (.imm (imm.signExtend 64))) n s = some t) :
    Corresponds p s t r cpu
      (.arithmetic (.cmp .b32 (.mem (memAddress seg b ix d) (.imm imm)))) n := by
  let a := memOffset s b ix d
  let v := readLE s.mem a 4
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, flags := .compare false v (imm.signExtend 64) } = some t at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  let q := { u with flags := compareFlags (v.truncate 32) imm r.flags }
  have span : UserSpan p.readable a 4 := allow.1
  have read := read_operand (r := u) (s := s) (d := d)
    ⟨cpu, r⟩ .b32 same low flat ds (.inl rfl) span aligned.1
  have events := read.bind
    (fun x => Sem.setFlags (compareFlags x.1 imm) ⟨cpu, r⟩ x.2)
  refine ⟨q, .read span (.inl rfl) aligned.1 events .ret, ?_, same, flat, rfl, ?_⟩
  · exact congrArg (· + BitVec.ofNat 64 n) pc
  · intro c take h
    have sx : narrow false (imm.signExtend 64) = imm := by
      change (imm.signExtend 64).truncate 32 = imm
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp [BitVec.getElem_signExtend, hi, show i < 64 by omega]
    have eq := compare_test false v (imm.signExtend 64) r.flags c take h
    rw [sx] at eq
    exact eq

/-- Both registers of the DS or SS address, when present, name low GPRs. -/
def sharedAddress (seg : Seg) (b : Gpr) (ix : Option Index) : Bool :=
  decide (seg = .ds ∨ seg = .ss) && decide (b.number < 16) &&
    decide ((ix.map (·.reg.number)).getD 0 < 16)

/-- A shared address uses an unbased segment and only low general registers. -/
theorem sharedAddress_ok (h : sharedAddress seg b ix = true) :
    LowAddress b ix ∧ (seg = .ds ∨ seg = .ss) := by
  simp only [sharedAddress, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨h.1.2, ?_⟩, h.1.1⟩
  intro i hi
  change ix = some i at hi
  subst ix
  exact h.2

/-- Check the operand widths, registers, segment, scale, displacement
and immediate of the finality helper's memory instructions. -/
def memoryOK (op : Instruction) : Instr → Bool
  | .move (.mov .b64 (.reg (.low dst) (.mem ⟨seg, .regs (some b) ix, d, .b64⟩))) =>
    sharedAddress seg b ix &&
      decide (dst.number < 16 ∧ op = .mov true (.reg dst.number) (memOperand b ix d))
  | .move (.mov .b32 (.reg (.low dst) (.mem ⟨seg, .regs (some b) ix, d, .b64⟩))) =>
    sharedAddress seg b ix &&
      decide (dst.number < 16 ∧ op = .mov false (.reg dst.number) (memOperand b ix d))
  | .move (.mov .b64 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩ (.reg (.low src)))) =>
    sharedAddress seg b ix &&
      decide (src.number < 16 ∧ op = .mov true (memOperand b ix d) (.reg src.number))
  | .arithmetic (.cmp .b32 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩ (.imm x))) =>
    sharedAddress seg b ix &&
      decide (op = .cmp false (memOperand b ix d) (.imm (x.signExtend 64)))
  | .branch (.ret .b64 pop) => decide (pop = 0 ∧ op = .ret)
  | _ => false

/-- Every pair accepted by the memory checker reaches corresponding
registers and memory after the permitted read, write or return. -/
theorem memoryOK_sound {op : Instruction} {i : Instr}
    (valid : memoryOK op i = true) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r) (noShadow : r.shadowActive = false)
    (allow : Allowed p s n op) (aligned : Aligned op n s)
    (exec : execute op n s = some t) (target : t.pc.toNat < 2 ^ 47) :
    Corresponds p s t r cpu i n := by
  unfold memoryOK at valid
  split at valid
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact load_same true _ addr ds same flags pc flat allow aligned exec
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact load_same false _ addr ds same flags pc flat allow aligned exec
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨ls, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact store_same _ ls addr ds same flags pc flat allow aligned exec
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain rfl := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact cmp_same _ addr ds same pc flat allow aligned exec
  · obtain ⟨rfl, rfl⟩ := of_decide_eq_true valid
    exact ret_same same flags flat noShadow allow aligned exec target
  · contradiction

#assert_axioms sharedAddress_ok
#assert_axioms memoryOK_sound

end BtcLean.Impl.ISA.X86.Rattle
