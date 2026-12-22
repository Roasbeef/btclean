import RattleMemory
import RattleMemoryFS

/-!
  # Reading and checking the Core stack guard

  IsFinalTx copies a thread-local stack guard to the stack and checks it
  with SUB in its epilogue. We recognize both FS-relative forms and
  ordinary 64-bit memory-to-register subtraction. The existing MOV and
  CMP checker handles the remaining data accesses.

  Checked claims:
  * MOV loads the shared word into the specified register.
  * SUB uses the loaded word in the result and every observed flag test.
  * Each supported instruction preserves the thread base on both machines.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}
  {a d : Word} {addr : Address} {dst : Gpr} {src : Operand}

private theorem sub_same (low : dst.number < 16) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r)
    (span : UserSpan p.readable a 8) (align : a.toNat % 8 = 0)
    (read : ReadsAt (readMem .b64 addr ⟨cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 n })
      s.mem a 8 (.ret (readLE s.mem a 8, { r with rip := r.rip + BitVec.ofNat 64 n })))
    (value : source { s with pc := s.pc + BitVec.ofNat 64 n } true src = readLE s.mem a 8)
    (exec : execute (.sub true (.reg dst.number) src) n s = some t) :
    Corresponds p s t r cpu
      (.arithmetic (.alu .sub .b64 (.inPlace (.reg (.low dst) (.mem addr))) .set)) n := by
  let y := source { s with pc := s.pc + BitVec.ofNat 64 n } true src
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n,
    regs := put s.regs dst.number (s.regs dst.number - y),
    flags := .compare true (s.regs dst.number) y } = some t at exec
  dsimp only [y] at exec
  rw [value, ← same _ low] at exec
  cases Option.some.inj exec
  let x := r.gpr.get dst
  let v := readLE s.mem a 8
  let q := { r with
    rip := r.rip + BitVec.ofNat 64 n,
    gpr := r.gpr.set dst (x - v), flags := compareFlags x v r.flags }
  have events := read.bind fun pair => Prog.ret ((), { pair.2 with
    gpr := pair.2.gpr.set dst (pair.2.gpr.get dst - pair.1),
    flags := compareFlags (pair.2.gpr.get dst) pair.1 pair.2.flags })
  refine ⟨q, .read span (.inr rfl) align events .ret, ?_,
    same.put dst (x - v), flat, rfl, compare_test true _ _ _⟩
  exact congrArg (· + BitVec.ofNat 64 n) pc

private theorem load_fs (dst : Gpr)
    (same : SameGprs s r) (flags : SameFlags s.flags r.flags) (pc : r.rip = s.pc) (flat : Flat r)
    (span : UserSpan p.readable a 8) (align : a.toNat % 8 = 0)
    (read : ReadsAt (readMem .b64 addr ⟨cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 n })
      s.mem a 8 (.ret (readLE s.mem a 8, { r with rip := r.rip + BitVec.ofNat 64 n })))
    (value : source { s with pc := s.pc + BitVec.ofNat 64 n } true src = readLE s.mem a 8)
    (exec : execute (.mov true (.reg dst.number) src) n s = some t) :
    Corresponds p s t r cpu (loadOp true dst addr) n := by
  let y := source { s with pc := s.pc + BitVec.ofNat 64 n } true src
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n,
    regs := put s.regs dst.number y } = some t at exec
  dsimp only [y] at exec
  rw [value] at exec
  cases Option.some.inj exec
  have events := read.bind fun x => writeGpr .b64 dst x.1 ⟨cpu, r⟩ x.2
  refine ⟨_, .read span (.inr rfl) align events .ret, ?_,
    same.put dst _, flat, rfl, flags⟩
  exact congrArg (· + BitVec.ofNat 64 n) pc

private theorem read_thread
    (flat : Flat r) (fs : r.fs.base = s.fsBase) (user : s.fsBase.toNat < 2 ^ 47)
    (offset : d.toNat + 8 ≤ 2 ^ 47)
    (span : UserSpan p.readable (addressOf s true none none 0 d) 8)
    (align : (addressOf s true none none 0 d).toNat % 8 = 0) :
    let u := { r with rip := r.rip + BitVec.ofNat 64 n }
    let a := addressOf s true none none 0 d
    ReadsAt (readMem .b64 (fsAddress d) ⟨cpu, r⟩ u) s.mem a 8 (.ret (readLE s.mem a 8, u)) := by
  have loc : addressOf s true none none 0 d = s.fsBase + d := by simp [addressOf]
  dsimp only
  rw [loc] at span align ⊢
  exact read_fs _ flat fs user offset span align

/-- The extra memory pairs needed for Core use FS with a low, nonnegative
displacement or a shared ordinary address and 64-bit subtraction. -/
def coreMemoryOK (op : Instruction) : Instr → Bool
  | .move (.mov .b64 (.reg (.low dst) (.mem ⟨.fs, .regs none none, disp, .b64⟩))) =>
    decide (dst.number < 16 ∧ disp.toNat + 8 ≤ 2 ^ 47 ∧
      op = .mov true (.reg dst.number) (fsOperand disp))
  | .arithmetic (.alu .sub .b64
      (.inPlace (.reg (.low dst) (.mem ⟨.fs, .regs none none, disp, .b64⟩))) .set) =>
    decide (dst.number < 16 ∧ disp.toNat + 8 ≤ 2 ^ 47 ∧
      op = .sub true (.reg dst.number) (fsOperand disp))
  | .arithmetic (.alu .sub .b64
      (.inPlace (.reg (.low dst) (.mem ⟨seg, .regs (some b) ix, disp, .b64⟩))) .set) =>
    sharedAddress seg b ix &&
      decide (dst.number < 16 ∧ op = .sub true (.reg dst.number) (memOperand b ix disp))
  | _ => false

/-- Each accepted instruction loads the permitted word, updates the same
registers and observed flags, and preserves the thread base. -/
theorem coreMemoryOK_sound {op : Instruction} {i : Instr}
    (valid : coreMemoryOK op i = true) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r) (fs : r.fs.base = s.fsBase)
    (user : s.fsBase.toNat < 2 ^ 47) (allow : Allowed p s n op) (aligned : Aligned op n s)
    (exec : execute op n s = some t) :
    Corresponds p s t r cpu i n ∧ t.fsBase = s.fsBase := by
  refine ⟨?_, execute_fsBase exec⟩
  unfold coreMemoryOK at valid
  split at valid
  · obtain ⟨_, off, rfl⟩ := of_decide_eq_true valid
    have read := read_thread (n := n) (cpu := cpu) (p := p) flat fs user off allow.1 aligned.2
    exact load_fs _ same flags pc flat allow.1 aligned.2 read rfl exec
  · obtain ⟨low, off, rfl⟩ := of_decide_eq_true valid
    have read := read_thread (n := n) (cpu := cpu) (p := p) flat fs user off allow.1 aligned.2
    exact sub_same low same pc flat allow.1 aligned.2 read rfl exec
  · rename_i dst seg b ix disp
    obtain ⟨legal, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨low, rfl⟩ := of_decide_eq_true eq
    obtain ⟨addrOk, ds⟩ := sharedAddress_ok legal
    let u := { r with rip := r.rip + BitVec.ofNat 64 n }
    have read := read_operand (r := u) (s := s) (d := disp) (permit := p.readable)
      ⟨cpu, r⟩ .b64 same addrOk flat ds (.inr rfl) allow.1 aligned.2
    exact sub_same low same pc flat allow.1 aligned.2 read rfl exec
  · contradiction

#assert_axioms coreMemoryOK_sound

end BtcLean.Impl.ISA.X86.Rattle
