import RattleSegment
import RattleReturn

/-!
  # Composing and observing complete processor segments

  Consecutive segments use the same physical array and processor.
  The concrete entry theorem initializes every low register from the
  small state and leaves all starting arithmetic flags arbitrary.

  Checked claims:
  * Concatenating segments adds their exact cycle counts.
  * Concrete entry states yield at least one execution result. Every
    execution result agrees on RIP, low registers and user memory.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open _root_.X86.Decode (Dialect)

variable {p : RV64.Permissions} {s t u : State} {post result : Nat → State → Prop}
  {tls : Bool} {k j : Nat}

private theorem bind_assoc {α β γ : Type} (tree : Prog α) (f : α → Prog β) (g : β → Prog γ) :
    (tree.bind f).bind g = tree.bind (fun x => (f x).bind g) := by
  induction tree with
  | ret x => rfl
  | exit e => rfl
  | ask req k ih => simp only [Prog.bind, ih]

private theorem cycles_add (cpu : CpuModel) (k j : Nat) (r : Regs) :
    cycles cpu (k + j) r = (cycles cpu k r).bind (cycles cpu j) := by
  induction k generalizing r with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    change (instructionCycle.run cpu r).bind (cycles cpu (k + j)) =
      ((instructionCycle.run cpu r).bind (cycles cpu k)).bind (cycles cpu j)
    rw [bind_assoc]
    exact congrArg (fun f => (instructionCycle.run cpu r).bind f) (funext ih)

/-- Two consecutive processor executions compose with no reset of the
RAM, register state or processor configuration at the intervening PC. -/
theorem Runs.append (first : Runs tls s t k) (last : Runs tls t u j) :
    Runs tls s u (k + j) := by
  intro d bias initial r ram cpu page start
  rw [cycles_add]
  exact (first cpu page start).bind _ fun _ _ mid => last cpu page mid

/-- A pointwise consequence of the endpoint holds on the same segment. -/
theorem Segment.mono (first : Segment p s post) (done : ∀ k t, post k t → result k t) :
    Segment p s result := by
  obtain ⟨pc, k, t, path, run, out⟩ := first
  exact ⟨pc, k, t, path, run, done k t out⟩

/-- A continuation beginning at the observed endpoint of a segment
extends the checked trace and adds its cycles. -/
theorem Segment.thenRun (first : Segment p s post)
    (next : ∀ k t, post k t → Segment p t (fun j u => result (k + j) u)) :
    Segment p s result := by
  obtain ⟨pc, k, t, path, run, out⟩ := first
  obtain ⟨_, j, u, trace, last, done⟩ := next k t out
  exact ⟨pc, k + j, u, path.trans trace, run.append last, done⟩

/-- The endpoint and cycle count are common to all complete executions
of the processor program from the concrete entry registers and RAM.
The same model also supplies at least one result. -/
def ConcreteSegment (p : RV64.Permissions) (s : State) (post : Nat → State → Prop) : Prop :=
  ∃ k t, CheckedTrace p s t ∧ post k t ∧
    ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      let obs := Realizes false bias (entryRegs s f) t
      RamRun bias obs (ramImage bias s.mem) (cycles d.cpu k (entryRegs s f)) ∧
        ∃ ram q, obs ram q

/-- Every completion has the specified register state and byte memory.
At least one completion exists for each processor, admissible physical
bias and choice of the initial flags. -/
theorem Segment.concrete (first : Segment p s post) (unknown : s.flags = .unknown) :
    ConcreteSegment p s post := by
  obtain ⟨pc, k, t, path, run, out⟩ := first
  refine ⟨k, t, path, out, ?_⟩
  intro d bias dial page f
  have start := realizes_entry (tls := false) s bias f unknown pc (by intro h; contradiction)
  have concrete := run dial page start
  exact ⟨concrete, concrete.result⟩

#assert_axioms Runs.append
#assert_axioms Segment.mono
#assert_axioms Segment.thenRun
#assert_axioms Segment.concrete

end BtcLean.Impl.ISA.X86.Rattle
