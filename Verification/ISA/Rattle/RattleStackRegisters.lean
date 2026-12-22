import RattleMemory

/-!
  # The saved frame pointer in a Go x86-64 call

  A register push uses the pre-decrement stack address. A register
  pop reads the old stack address before writing the destination.
  Rattle and btclean see the same eight bytes at both addresses.

  Checked claims:
  * PUSH changes the permitted stack slot and moves RSP down.
  * POP reads the permitted stack slot and moves RSP up before writing.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}

/-- A permitted word push stores its source before decrementing RSP. -/
theorem push_value {permit : Word → Prop}
    (e : Sem.Env) (v : Word) (flat : Flat r)
    (span : UserSpan permit (r.gpr.get .rsp - 8) 8)
    (aligned : (r.gpr.get .rsp - 8).toNat % 8 = 0) :
    WritesAt (Sem.pushValue v e r) (r.gpr.get .rsp - 8) 8 v
      (.ret ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp - 8) })) := by
  have addr : Sem.stackOffset (-8) e r = .ret (r.gpr.get .rsp - 8, r) := by
    unfold Sem.stackOffset
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), stackBits64 flat]
    simp [Bits.slice, Bits.zext, BitVec.sub_eq_add_neg]
    rfl
  have slot : Sem.stackSlot 64 1 e r = Sem.locate .ss (r.gpr.get .rsp - 8) 8 .write e r := by
    unfold Sem.stackSlot
    exact bind_ret _ addr
  have loc := locate_aligned e flat (seg := .ss) (.inr rfl) (.inr rfl) span aligned .write
  rw [← slot] at loc
  have events := (loc.store e v (.inr rfl)).bind
    (fun x => Sem.moveStack (-8) e x.2)
  rw [program_bind_assoc] at events
  have step : (Prog.ret ((), r)).bind (fun x => Sem.moveStack (-8) e x.2) =
      .ret ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp - 8) }) := by
    rw [BitVec.sub_eq_add_neg]
    exact moveStack64 e flat _
  rw [step] at events
  exact events

/-- Saving a low 64-bit register stores its original value at RSP minus
eight and updates the stack pointer to that address. -/
theorem register_push (src : Gpr) (low : src.number < 16)
    (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r)
    (span : UserSpan p.writable (s.regs 4 - 8) 8)
    (aligned : (s.regs 4 - 8).toNat % 8 = 0)
    (exec : execute (.push src.number) n s = some t) :
    Corresponds p s t r cpu (.stack (.push .b64 (.reg (.low src)))) n := by
  cases Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have equal : u.gpr.get .rsp = s.regs 4 := same .rsp (by decide)
  have events := push_value (r := u) ⟨cpu, r⟩ (u.gpr.get src) flat
    (equal.symm ▸ span) (by rw [equal]; exact aligned)
  have val : u.gpr.get src = s.regs src.number := same _ low
  rw [equal] at events
  have writes : WritesAt ((Instr.stack (.push .b64 (.reg (.low src)))).dispatch ⟨cpu, r⟩ u)
      (s.regs 4 - 8) 8 (s.regs src.number)
      (.ret ((), { u with gpr := u.gpr.set .rsp (s.regs 4 - 8) })) := by
    rw [← val]
    exact events
  exact ⟨_, .write span (.inr rfl) aligned writes .ret, congrArg (· + BitVec.ofNat 64 n) pc,
    same.put .rsp _, flat, rfl, flags⟩

/-- Restoring a register uses the value read before advancing RSP. -/
theorem register_pop (dst : Gpr) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r)
    (span : UserSpan p.readable (s.regs 4) 8) (aligned : (s.regs 4).toNat % 8 = 0)
    (exec : execute (.pop dst.number) n s = some t) :
    Corresponds p s t r cpu (.stack (.pop .b64 (.reg (.low dst)))) n := by
  cases Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have equal : u.gpr.get .rsp = s.regs 4 := same .rsp (by decide)
  have read := pop_value (r := u) ⟨cpu, r⟩ s.mem flat
    (equal.symm ▸ span) (by rw [equal]; exact aligned)
  rw [equal] at read
  have events := read.bind (fun x => writeGpr .b64 dst x.1 ⟨cpu, r⟩ x.2)
  exact ⟨_, .read span (.inr rfl) aligned events .ret, congrArg (· + BitVec.ofNat 64 n) pc,
    (same.put .rsp _).put dst _, flat, rfl, flags⟩

#assert_axioms push_value
#assert_axioms register_push
#assert_axioms register_pop

end BtcLean.Impl.ISA.X86.Rattle
