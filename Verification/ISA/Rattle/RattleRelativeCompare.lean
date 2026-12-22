import RattleCoreRegister

/-!
  # A comparison against a RIP-relative word

  Checked claims:
  * The processor reads four aligned bytes at the displacement from the next RIP.
  * The comparison flags agree with the checked instruction for each observable condition.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- A 32-bit RIP-relative comparison reads its left operand from the
address relative to the next instruction. Both models use the low
32 bits of the immediate and agree on every observed branch condition. -/
theorem compare_relative {p : RV64.Permissions} {s t : State} {r : Regs}
    {cpu : CpuModel} {n : Nat} {d : Word} {seg : Seg} (imm : BitVec 32)
    (ds : seg = .ds ∨ seg = .ss) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.cmp false (.rip d) (.imm (imm.signExtend 64))))
    (aligned : Aligned (.cmp false (.rip d) (.imm (imm.signExtend 64))) n s)
    (exec : execute (.cmp false (.rip d) (.imm (imm.signExtend 64))) n s = some t) :
    Corresponds p s t r cpu
      (.arithmetic (.cmp .b32 (.mem ⟨seg, .rip, d, .b64⟩ (.imm imm)))) n := by
  let a := s.pc + BitVec.ofNat 64 n + d
  let v := readLE s.mem a 4
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n, flags := .compare false v (imm.signExtend 64) } = some t at exec
  obtain rfl := Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  let q := { u with flags := compareFlags (v.truncate 32) imm r.flags }
  let address : Address := ⟨seg, .rip, d, .b64⟩
  let e : Sem.Env := ⟨cpu, r⟩
  have span : UserSpan p.readable a 4 := allow.1
  have ea : effectiveAddress address e u = .ret (a, u) := by
    change Prog.ret (r.rip + BitVec.ofNat 64 n + d, u) = _
    rw [pc]
  have atAddr : Translates (locateMem address 4 .read e u)
      .read a 4 (fun x => .ret (List.range' x 4, u)) := by
    unfold locateMem
    rw [bind_ret _ ea]
    exact locate_aligned (r := u) e flat ds (.inl rfl) span aligned.1 .read
  have events := (atAddr.load e s.mem 32 (.inl rfl) rfl).bind
    (fun x => Sem.setFlags (compareFlags x.1 imm) e x.2)
  refine ⟨q, .read span (.inl rfl) aligned.1 events .ret, ?_, same, flat, rfl, ?_⟩
  · exact congrArg (· + BitVec.ofNat 64 n) pc
  have eq := compare_test false v (imm.signExtend 64) r.flags
  rw [narrow_sign] at eq
  exact eq

#assert_axioms compare_relative

end BtcLean.Impl.ISA.X86.Rattle
