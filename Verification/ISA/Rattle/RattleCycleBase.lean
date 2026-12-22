import RattleEffects
import X86.Cycle

/-!
  # User control state for a Rattle instruction cycle

  At a cycle boundary the trap and breakpoint registers affect both
  instruction fetch and dispatch. We keep the arithmetic flags and
  integer registers unrestricted here.

  Checked claims:
  * Integer instructions that preserve the control state preserve these conditions.
  * Disabled debug registers match no code, data or port addresses.
  * The checks before fetching a byte complete without changing the registers.
  * No enabled breakpoint wraps the operand accesses during dispatch.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The user-mode controls select the long-mode decoder with address tags
and APX off. No debug, virtual-interrupt or branch-tracking event is due. -/
structure Ordinary (r : Regs) : Prop where
  /-- The untagged user-mode addressing conditions hold. -/
  flat : Flat r
  /-- Returns use only the ordinary stack. -/
  shadow : r.shadowActive = false
  /-- Indirect branch tracking is disabled. -/
  tracking : r.tracking = false
  /-- The decoder treats segment overrides in the ordinary way. -/
  untagged : r.efer.uaie = false
  /-- No APX extension is active. -/
  apx : (r.cr4.osxsave && r.xcr0.apx) = false
  /-- All four hardware breakpoint pairs are disabled. -/
  debug : r.debug.dr7.enables = 0#8
  /-- No breakpoint or bus-lock trap is pending. -/
  pending : r.trapPending = false
  /-- No virtual interrupt is due. -/
  interrupt : virtualInterruptDue r = false
  /-- No instruction is delaying a trap. -/
  delay : r.interruptShadow = .none
  /-- The processor is not resuming a faulting instruction. -/
  resume : r.systemFlags.rf = false
  /-- Single stepping is off. -/
  step : r.systemFlags.tf = false

variable {r q : Regs}

/-- Disabling indirect branch tracking leaves no pending ENDBR requirement. -/
theorem Ordinary.branch (h : Ordinary r) : r.awaitsEndbranch = false := by
  simp [Regs.awaitsEndbranch, h.tracking]

/-- Instructions that change only integer results, flags and RIP leave
the ordinary user configuration intact. -/
theorem Controls.ordinary (h : Controls r q) (start : Ordinary r) : Ordinary q := by
  rw [show q = _ from h]
  exact ⟨start.flat, start.shadow, start.tracking, start.untagged, start.apx,
    start.debug, start.pending, start.interrupt, start.delay, start.resume, start.step⟩

private theorem unwatched (d : Debug) (off : d.dr7.enables = 0#8) (w : BreakpointKind)
    (active : w ≠ .off) : d.watching w = [] := by
  have disabled (i : Nat) : d.dr7.kind i = .off := by
    unfold Dr7.kind
    rw [off]
    simp [Bits.lane, Bits.slice, Bits.zext]
  simp [Debug.watching, disabled, Ne.symm active]

private theorem slots (e : Sem.Env) (quiet : Ordinary r) :
    Sem.comparedSlots e r = .ret (r.debug, r) := by
  unfold Sem.comparedSlots
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), quiet.debug]
  rfl

private theorem inactive (e : Sem.Env) (quiet : Ordinary r) (w : BreakpointKind)
    (active : w ≠ .off) : Sem.breakpoints w e r = .ret ([], r) := by
  unfold Sem.breakpoints
  have reg : Sem.regs e r = .ret (r, r) := rfl
  rw [bind_ret _ (show Sem.cpu e r = .ret (e.cpu, r) by rfl), bind_ret _ (slots e quiet),
    bind_ret _ reg, bind_ret _ reg, unwatched _ quiet.debug w active]
  simp only [List.any_nil, Bool.and_false]
  rfl

/-- With no data or port breakpoints, watching an instruction's accesses
produces exactly its original program. -/
theorem ordinary_watching (e : Sem.Env) (quiet : Ordinary r) (d : Choice) (m : Sem Unit) :
    Sem.watchingAccesses d m e r = m e r := by
  have inactiveAll : Sem.activeBreakpoints e r = .ret (⟨[], [], []⟩, r) := by
    unfold Sem.activeBreakpoints
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl),
      bind_ret _ (inactive e quiet .memory (by decide)),
      bind_ret _ (inactive e quiet .port (by decide))]
    rfl
  unfold Sem.watchingAccesses
  rw [bind_ret _ inactiveAll]
  rfl

private theorem no_hits (e : Sem.Env) (quiet : Ordinary r) :
    Sem.codeHits e r = .ret (0#4, r) := by
  unfold Sem.codeHits
  have reg : Sem.regs e r = .ret (r, r) := rfl
  rw [bind_ret _ reg, bind_ret _ (inactive e quiet .code (by decide))]
  unfold Sem.dropUndefined
  rw [bind_ret _ reg, unwatched _ quiet.debug .code (by decide),
    unwatched _ quiet.debug .port (by decide), ite_self]
  simp [Sem.hitsAt, Bits.ofFlags]
  rfl

private theorem clear_debug (e : Sem.Env) (quiet : Ordinary r) :
    Sem.checkBreakpoints e r = .ret ((), r) := by
  have reg : Sem.regs e r = .ret (r, r) := rfl
  have memory : Sem.memoryBreakpoint e r = .ret ((), r) := by
    unfold Sem.memoryBreakpoint
    rw [bind_ret _ reg, quiet.pending]
    rfl
  have code : Sem.codeBreakpoint e r = .ret ((), r) := by
    unfold Sem.codeBreakpoint
    rw [bind_ret _ (no_hits e quiet), bind_ret _ reg, BitVec.zero_and]
    rfl
  unfold Sem.checkBreakpoints
  rw [bind_ret _ reg, quiet.delay]
  change (Sem.memoryBreakpoint >>= fun _ => Sem.codeBreakpoint) e r = _
  rw [bind_ret _ memory]
  exact code

/-- In the ordinary configuration, the checks before fetch neither request
an event nor alter the registers. -/
theorem ordinary_before (e : Sem.Env) (quiet : Ordinary r) :
    beforeFetch r e r = .ret ((), r) := by
  unfold beforeFetch
  rw [quiet.interrupt]
  exact clear_debug e quiet

#assert_axioms Controls.ordinary
#assert_axioms ordinary_before
#assert_axioms ordinary_watching

end BtcLean.Impl.ISA.X86.Rattle
