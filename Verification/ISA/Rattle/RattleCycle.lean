import RattleCycleBase
import RattleFetch
import RattleResolves

/-!
  # A complete user-mode Rattle instruction cycle

  The cycle reads the current controls to select the decoder. The
  instruction may issue memory requests and processor choices. We
  retain each such event while accounting for the checks that wrap
  dispatch.

  Checked claims:
  * An exact decode uses the requested bytes and runs the decoded instruction.
  * The running instruction has the RIP and control state assumed by dispatch.
  * A completed dispatch with unchanged controls finishes without a debug trap.
  * Every allowed resolution of processor choices satisfies the same property.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open _root_.X86.Decode (Dialect)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {r q : Regs} {p : RV64.Permissions} {m last : Memory} {i : Instr}
  {permit : Word → Prop} {bs : List Byte} {d : Dialect}

private theorem dialect (quiet : Ordinary r) (dial : d = intel ∨ d = amd) :
    Decode.dialectOf r ⟨d.cpu, r⟩ r = .ret (d, r) := by
  unfold Decode.dialectOf
  rw [quiet.untagged, quiet.flat.1, quiet.apx]
  rcases dial with rfl | rfl <;> rfl

private theorem prepare (quiet : Ordinary r) (e : Sem.Env) :
    (Sem.modifyRegs fun t =>
      { t with
        rip := t.addressWidth.wrap t.rip, interruptShadow := .none, systemFlags.rf := false })
        e r = .ret ((), r) := by
  have wrap : r.addressWidth.wrap r.rip = r.rip := by
    rw [Regs.addressWidth, Regs.in64BitMode, quiet.flat.1]
    rfl
  dsimp only [Sem.modifyRegs]
  rw [wrap, ← quiet.delay, ← quiet.resume]

private theorem endbranch (quiet : Ordinary r) (cpu : CpuModel) (u : Regs) (b : Bool) :
    Sem.when b Sem.checkEndbranch ⟨cpu, r⟩ u = .ret ((), u) := by
  cases b
  · rfl
  · change Sem.checkEndbranch ⟨cpu, r⟩ u = _
    unfold Sem.checkEndbranch
    rw [bind_ret _ (show Sem.startRegs ⟨cpu, r⟩ u = .ret (r, u) by rfl), quiet.branch]
    rfl

private theorem run_plain (quiet : Ordinary r) (cpu : CpuModel) (u : Regs) (instr : Instr) :
    instr.run ⟨cpu, r⟩ u = instr.dispatch ⟨cpu, r⟩ u := by
  unfold Instr.run
  rw [bind_ret _ (show Sem.regs ⟨cpu, r⟩ u = .ret (u, u) by rfl),
    bind_ret _ (endbranch quiet cpu u _)]

private theorem fetched (quiet : Ordinary r) (cpu : CpuModel) (ip : Word) (instr : Instr) :
    runFetched r (some instr) ⟨cpu, r⟩ { r with rip := ip } =
      (instr.dispatch ⟨cpu, r⟩ { r with rip := ip }).bind
        (fun x => singleStep instr r ⟨cpu, r⟩ x.2) := by
  let u := { r with rip := ip }
  have init : Ordinary u := Controls.ordinary (r := r) rfl quiet
  rw [runFetched, Instr.runWithTraps, Instr.runWithTrapsAs,
    bind_ret _ (prepare init ⟨cpu, r⟩)]
  change Prog.bind (Sem.watchingAccesses instr.trapChoice instr.run ⟨cpu, r⟩ u) _ = _
  rw [ordinary_watching _ init, run_plain quiet]

/-- With single stepping off and controls unchanged the post-instruction
trap check returns normally, preserving the dispatch result. -/
theorem finish_cycle (quiet : Ordinary r) (controls : Controls r q) (cpu : CpuModel)
    (instr : Instr) : singleStep instr r ⟨cpu, r⟩ q = .ret ((), q) := by
  have noStep : instr.stepTrap r ⟨cpu, r⟩ q = .ret (false, q) := by
    unfold Instr.stepTrap
    rw [bind_ret _ (show Sem.regs ⟨cpu, r⟩ q = .ret (q, q) by rfl),
      quiet.step, (controls.ordinary quiet).step]
    rfl
  unfold singleStep
  rw [bind_ret _ noStep]
  rfl

/-- A continuation that finishes on the returned registers preserves
every event and the final memory. -/
theorem Effects.bind {tree : Prog (Unit × Regs)} (effects : Effects p m tree last q)
    (f : Unit × Regs → Prog (Unit × Regs)) (done : f ((), q) = .ret ((), q)) :
    Effects p m (tree.bind f) last q := by
  induction effects with
  | ret =>
    change Effects _ _ (f _) _ _
    rw [done]
    exact .ret
  | fence _ ih => exact .fence (ih done)
  | read span width aligned events _ ih =>
    exact .read span width aligned (events.bind f) (ih done)
  | write span width aligned events _ ih =>
    exact .write span width aligned (events.bind f) (ih done)

/-- Rattle's instruction cycle fetches the entire decoded slice, then
executes the instruction followed by its single-step check. -/
theorem cycle_fetch (quiet : Ordinary r) (dial : d = intel ∨ d = amd)
    (span : UserSpan permit r.rip bs.length) (decoded : decodeBytes d bs = some i) :
    Fetches (instructionCycle ⟨d.cpu, r⟩ r) r.rip [] bs
      ((i.dispatch ⟨d.cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 bs.length }).bind
        (fun x => singleStep i r ⟨d.cpu, r⟩ x.2)) := by
  let e : Sem.Env := ⟨d.cpu, r⟩
  unfold instructionCycle cycleWithin cycleWith
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), bind_ret _ (ordinary_before e quiet),
    bind_ret _ (dialect quiet dial), ← fetched quiet]
  exact (fetch_exact e r quiet.flat d span decoded).bind (fun x => runFetched r x.1 e x.2)

/-- For a dispatch with fixed effects and unchanged controls, a whole
cycle consumes the fetched bytes then has exactly those effects. -/
theorem cycle_exact (quiet : Ordinary r) (dial : d = intel ∨ d = amd)
    (span : UserSpan permit r.rip bs.length) (decoded : decodeBytes d bs = some i)
    (eff : Effects p m (i.dispatch ⟨d.cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 bs.length })
      last q) (controls : Controls r q) :
    ∃ tree, Fetches (instructionCycle ⟨d.cpu, r⟩ r) r.rip [] bs tree ∧
      Effects p m tree last q :=
  ⟨_, cycle_fetch quiet dial span decoded, eff.bind _ (finish_cycle quiet controls _ _)⟩

/-- If every resolution of dispatch choices returns with the required
registers and memory, every resolution after instruction fetch does too. -/
theorem cycle_resolves {post : Regs → Prop} (quiet : Ordinary r) (dial : d = intel ∨ d = amd)
    (span : UserSpan permit r.rip bs.length) (decoded : decodeBytes d bs = some i)
    (eff : Resolves (fun t => ∃ q, Effects p m t last q ∧ Controls r q ∧ post q)
      (i.dispatch ⟨d.cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 bs.length })) :
    ∃ tree, Fetches (instructionCycle ⟨d.cpu, r⟩ r) r.rip [] bs tree ∧
      Resolves (fun t => ∃ q, Effects p m t last q ∧ Controls r q ∧ post q) tree := by
  refine ⟨_, cycle_fetch quiet dial span decoded, eff.bind _ ?_⟩
  rintro t ⟨u, events, controls, result⟩
  exact .done ⟨u, events.bind _ (finish_cycle quiet controls _ _), controls, result⟩

#assert_axioms finish_cycle
#assert_axioms Effects.bind
#assert_axioms cycle_fetch
#assert_axioms cycle_exact
#assert_axioms cycle_resolves

end BtcLean.Impl.ISA.X86.Rattle
