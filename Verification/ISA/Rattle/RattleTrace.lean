import RattleRun

/-!
  # From finite checked traces to full instruction cycles

  The checked return theorem uses a sequence of checked steps and
  identifies its last byte as RET. To see that it is the first RET,
  restrict executable permissions to exclude the caller. All memory
  requests still use the original read and write permissions.

  Checked claims:
  * A mapped symbol stays mapped throughout the trace.
  * Every continuing instruction leads to another checked boundary.
  * The resulting finite sequence of full cycles ends at the public
    return and works for every admissible processor choice.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV (readLE)

variable {s t u entry before after : State} {code : Array Byte} {base target : Word}
  {ops : Intervals} {p : RV64.Permissions} {tls : Bool} {rules : Instruction → Instr → Bool}
  {post : State → Prop}

/-- The saved caller address is outside the callee image. -/
def Outside (target base : Word) (code : Array Byte) : Prop :=
  ∀ off, off < code.size → base + BitVec.ofNat 64 off ≠ target

/-- Stop tracking instruction fetches at the saved caller address. -/
def callee (p : RV64.Permissions) (target : Word) : RV64.Permissions :=
  ⟨fun x => p.executable x ∧ x ≠ target, p.readable, p.writable,
    fun x h => p.protectedCode x h.1⟩

/-- Excluding the saved caller leaves the whole callee executable. -/
theorem callee_span (span : UserSpan p.executable base code.size)
    (outside : Outside target base code) :
    UserSpan (callee p target).executable base code.size := by
  refine ⟨span.1, fun i hi => ?_⟩
  exact ⟨(span.2 i hi).1, (span.2 i hi).2, outside i hi⟩

private theorem executable (step : CheckedStep p s t) : p.executable s.pc := by
  obtain ⟨_, _, _, len, ex, _⟩ := step
  simpa using (ex.2 0 len).2

private theorem leading (rest : CheckedTrace p t before)
    (last : CheckedStep p before after) : p.executable t.pc := by
  rcases rest.cases_head with rfl | ⟨_, step, _⟩
  · exact executable last
  exact executable step

/-- A checked step cannot modify any byte of the executable image. -/
theorem still_mapped (span : UserSpan p.executable base code.size)
    (mapped : Mapped base code s.mem) (step : CheckedStep p s t) :
    Mapped base code t.mem := by
  have trace : CheckedTrace p s t := .single step
  intro i hi
  exact (trace.frame (p.protectedCode _ (span.2 i hi).2)).trans (mapped i hi)

private theorem continuing {op : Instruction} {n : Nat}
    (first : FirstReturn entry target) (pre : Relation.ReflTransGen NonReturn entry s)
    (read : firstDecode (parcels s.mem s.pc) 15 = some (op, n))
    (exec : execute op n s = some t) (next : t.pc ≠ target) : op ≠ .ret := by
  intro eq
  subst op
  cases Option.some.inj exec
  exact next (first _ pre _ read)

/-- The paired return includes the original checked path, its first RET,
and a common positive cycle count reaching the same final state. -/
def PairedReturn (tls : Bool) (p : RV64.Permissions) (s : State) (post : State → Prop) : Prop :=
  ∃ before after k, CheckedTrace p s before ∧ Relation.ReflTransGen NonReturn s before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before after ∧ post after ∧ Runs tls s after (k + 1)

private theorem run_suffix (full : allCovered rules code = true)
    (sound : SoundRules tls rules) (scan : sweep code 0 code.size = some ops)
    (branches : closed ops = true) (span : UserSpan p.executable base code.size)
    (stop : ¬p.executable target) (first : FirstReturn entry target)
    (align : AlignedUntilRet entry) (localOnly : NoCallUntilRet entry)
    (last : CheckedStep p before after) (path : CheckedTrace p s before) :
    Relation.ReflTransGen NonReturn entry s → Mapped base code s.mem →
    Boundary base ops s → Relation.ReflTransGen NonReturn entry before ∧
      ∃ k, Runs tls s after (k + 1) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro pre mapped atPC
    exact ⟨pre, 0, Runs.prepend (runs_zero tls after) full sound scan mapped atPC last
      (localOnly _ pre) (align _ pre)⟩
  | @head a b step tail ih =>
    intro pre mapped atPC
    have image := still_mapped span mapped step
    have advance : b.pc ≠ target := fun eq => stop (eq ▸ leading tail last)
    obtain ⟨off, width, op, mem, addr⟩ := atPC
    have dec := fetch_of_decodeAt mapped (sweep_decodes scan mem)
    rw [← addr] at dec
    have next := step
    obtain ⟨_, _, read, _, _, _, exec, _⟩ := next
    cases Option.some.inj (dec.symm.trans read)
    have noRet := continuing first pre dec exec advance
    have noCall : ∀ d, op ≠ .call d := by
      intro d eq
      subst op
      exact localOnly _ pre _ _ dec
    have atNext := (closed_step branches addr mem noRet noCall exec).1
    obtain ⟨beforeRet, k, rest⟩ := ih (pre.tail ⟨op, width, dec, noRet, exec⟩) image atNext
    exact ⟨beforeRet, k + 1, Runs.prepend rest full sound scan mapped ⟨off, width, op, mem, addr⟩
      step (localOnly _ pre) (align _ pre)⟩

/-- A checked public return from a covered symbol lifts to finitely
many processor cycles ending with the first RET on the same input. -/
theorem paired_return (full : allCovered rules code = true)
    (sound : SoundRules tls rules) (branches : (sweep code 0 code.size).any closed = true)
    (mapped : Mapped base code s.mem) (span : UserSpan p.executable base code.size)
    (pc : s.pc = base) (stop : ¬p.executable target) (first : FirstReturn s target)
    (align : AlignedUntilRet s) (localOnly : NoCallUntilRet s) (ret : Returns p s post) :
    PairedReturn tls p s post := by
  obtain ⟨xs, scan, valid⟩ := (Option.any_eq_true _ _).mp branches
  obtain ⟨b, z, path, last, step, ok⟩ := ret
  obtain ⟨pre, k, runs⟩ := run_suffix full sound scan valid span stop first align localOnly
    step path .refl mapped (closed_entry valid pc)
  exact ⟨b, z, k, path, pre, last, step, ok, runs⟩

#assert_axioms callee_span
#assert_axioms still_mapped
#assert_axioms paired_return

end BtcLean.Impl.ISA.X86.Rattle
