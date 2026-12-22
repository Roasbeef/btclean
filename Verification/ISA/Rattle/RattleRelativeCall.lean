import RattleStackRegisters
import RattleObservations

/-!
  # An x86-64 near CALL to a canonical user address

  A valid call target cannot trigger the early fault handler. Either
  answer to Rattle's fault-order choice issues the same stack store
  and instruction-stream fence. The saved value is the fallthrough RIP.

  Checked claims:
  * Both choices push the return address at RSP minus eight.
  * The fence and transfer preserve the caller's other registers.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}

private theorem early_check (e : Sem.Env) (r : Regs) (ip : Word) (extra : Sem Unit)
    (mode : r.mode = .long64) (canon : Segmentation.canonical r ip = true) :
    Sem.beforeFault (Sem.checkTarget ip) extra e r = .ret ((), r) := by
  have ok : Sem.checkTarget ip e r = .ret ((), r) := by
    unfold Sem.checkTarget Sem.void
    rw [bind_ret _ (code_address e r ip mode canon)]
    rfl
  let test : Sem (Unit × Regs) := do return (← Sem.checkTarget ip, ← Sem.regs)
  have success : test e r = .ret (((), r), r) := by
    unfold test
    rw [bind_ret _ ok]
    rfl
  have detached : Sem.detach test e r = .ret (.ret ((), r), r) := by
    unfold Sem.detach
    rw [success]
    rfl
  have accepted : Sem.attempt test e r = .ret (.inr ((), r), r) := by
    unfold Sem.attempt
    rw [bind_ret _ detached]
    rfl
  unfold Sem.beforeFault Sem.onFault
  rw [bind_ret _ accepted]
  rfl

private theorem guarded_push (e : Sem.Env) (r : Regs) (shadowed : Bool)
    (guard : Sem Unit) (safe : guard e r = .ret ((), r))
    (off : r.shadowActive = false) :
    pushReturn .b64 shadowed (Sem.unlessShown .badCallPushes guard) e r =
      .ask (.choice .badCallPushes) (fun _ => Sem.pushValue r.rip e r) := by
  unfold pushReturn
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl)]
  simp only [off, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  change Prog.ask (.choice .badCallPushes) _ = Prog.ask (.choice .badCallPushes) _
  congr 1
  funext b
  cases b
  · change (guard >>= fun _ => Sem.pushValue r.rip) e r = _
    rw [bind_ret _ safe]
  · rfl

private def finishCall (e : Sem.Env) (ip : Word) (x : Unit × Regs) : Prog (Unit × Regs) :=
  (do
    popAtFault .b64 (Sem.checkTarget ip)
    Sem.jump ip) e x.2

private theorem dispatch_call (e : Sem.Env) (r : Regs) (d : Word)
    (flat : Flat r) (off : r.shadowActive = false) (target : (r.rip + d).toNat < 2 ^ 47) :
    (Instr.branch (.call .b64 d)).dispatch e r =
      .ask (.choice .badCallPushes) (fun _ =>
        (Sem.pushValue r.rip e r).bind (finishCall e (r.rip + d))) := by
  let ip := r.rip + d
  change callTo .b64 ip (d != 0#64) e r = _
  unfold callTo
  have noFault := early_check e r ip
    (Sem.whenShown .badCallChecksStack (Sem.void (Sem.stackSlot 64 1))) flat.1
    (canonical_user _ _ target)
  change (pushReturn .b64 _ _ e r).bind (finishCall e ip) = _
  erw [guarded_push e r _ _ noFault off]
  rfl

private theorem finish_call (e : Sem.Env) (r : Regs) (ip : Word)
    (flat : Flat r) (off : r.shadowActive = false) (target : ip.toNat < 2 ^ 47) :
    finishCall e ip ((), r) =
      .ask (.fence .discardRewritten) (fun _ => .ret ((), { r with rip := ip })) := by
  have skip : popAtFault .b64 (Sem.checkTarget ip) e r = .ret ((), r) := by
    unfold popAtFault
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), off]
    rfl
  unfold finishCall
  rw [bind_ret _ skip]
  exact jump_user e r ip flat.1 (canonical_user _ _ target)

/-- A permitted direct CALL resolves both choices and saves the
fallthrough PC to the actual stack before fencing and resuming
at the canonical callee address in the linked execution. -/
theorem relative_call (d : Word) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r) (off : r.shadowActive = false)
    (span : UserSpan p.writable (s.regs 4 - 8) 8) (aligned : (s.regs 4 - 8).toNat % 8 = 0)
    (exec : execute (.call d.toInt) n s = some t) (target : t.pc.toNat < 2 ^ 47) :
    Handles p s t r cpu (.branch (.call .b64 d)) n := by
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have equal : u.gpr.get .rsp = s.regs 4 := same .rsp (by decide)
  let ip := u.rip + d
  change some { s with
    pc := s.pc + BitVec.ofNat 64 n + BitVec.ofInt 64 d.toInt,
    regs := put s.regs 4 (s.regs 4 - 8),
    mem := Btcd.RiscV.storeLE 8 s.mem (s.regs 4 - 8) (s.pc + BitVec.ofNat 64 n) } = some t at exec
  rw [BitVec.ofInt_toInt, ← pc] at exec
  cases Option.some.inj exec
  unfold Handles
  rw [dispatch_call _ u d flat off target]
  apply Resolves.choice
  intro _
  let e := Sem.Env.mk cpu r
  let next := { u with gpr := u.gpr.set .rsp (s.regs 4 - 8) }
  have events := push_value (r := u) e u.rip flat
    (equal.symm ▸ span) (by rw [equal]; exact aligned)
  rw [equal] at events
  have done := events.bind (finishCall e ip)
  change WritesAt _ _ _ _ (finishCall e ip ((), next)) at done
  rw [finish_call e next ip flat off target] at done
  exact .done ⟨_, .write span (.inr rfl) aligned done (.fence .ret),
    rfl, rfl, same.put .rsp _, flat, flags⟩

#assert_axioms relative_call

end BtcLean.Impl.ISA.X86.Rattle
