import BtcLean.Impl.ISA.RV64.CoreExecuteRun

/-!
  # RV64 ExecuteWitnessScript before EvalScript keeps the execution data

  Up to the call of EvalScript, ExecuteWitnessScript writes only its own
  frame, the stack it copies and the status word. The proofs of that part
  see the call with no execution data that may change, and the call with the
  whole of it from the call of EvalScript on.

  Checked claims:
  * `ExecuteSetting.narrow`, `ExecuteEntry.narrow`: the call without
    execution data has the setting and the entry of the call.
  * `ExecuteStage.widen`, `ExecuteDone.widen`: the states of the narrow call
    are states of the call.
  * `ExecuteStage.kept`: in a state of the narrow call the execution data has
    the bytes from the start.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open CoreSpend hiding Linked

/-- The call with no execution data that it may change. -/
def ExecuteCall.narrow (C : ExecuteCall) : ExecuteCall := { C with execSize := 0 }

/-- The narrow call has the frame of the call. -/
@[simp] theorem ExecuteCall.narrow_sp (C : ExecuteCall) : C.narrow.sp = C.sp := rfl

/-- And its status word. -/
@[simp] theorem ExecuteCall.narrow_err (C : ExecuteCall) : C.narrow.err = C.err := rfl

/-- And its execution data. -/
@[simp] theorem ExecuteCall.narrow_exec (C : ExecuteCall) : C.narrow.exec = C.exec := rfl

/-- And its local variables. -/
@[simp] theorem ExecuteCall.narrow_cells (C : ExecuteCall) : C.narrow.cells = C.cells := rfl

/-- And its registers. -/
@[simp] theorem ExecuteCall.narrow_main (C : ExecuteCall) : C.narrow.main = C.main := rfl

/-- And its script. -/
@[simp] theorem ExecuteCall.narrow_code (C : ExecuteCall) : C.narrow.code = C.code := rfl

/-- And its script object. -/
@[simp] theorem ExecuteCall.narrow_script (C : ExecuteCall) : C.narrow.script = C.script := rfl

/-- And its flags. -/
@[simp] theorem ExecuteCall.narrow_flags (C : ExecuteCall) : C.narrow.flags = C.flags := rfl

/-- And its version. -/
@[simp] theorem ExecuteCall.narrow_version (C : ExecuteCall) : C.narrow.version = C.version :=
  rfl

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {src out value status : Word} {C : ExecuteCall}
  {mine : List (Word × Nat)} {k cap : Nat} {rows : List StackRow}
  {vals : List (Word × Nat × Word)} {u v : State}

/-- An empty range hits nothing. -/
private theorem empty_part (a : Word) (q : Word × Nat) : Part (a, 0) q :=
  fun _ hit => absurd hit (Nat.not_lt_zero _)

/-- An empty range is apart from everything. -/
private theorem empty_apart (a : Word) (q : Word × Nat) : Apart q (a, 0) :=
  fun _ _ hit => absurd hit (Nat.not_lt_zero _)

/-- Every range of the narrow call is part of one of the call. -/
private theorem narrow_parts : ∀ r ∈ executeShape.range C.sp :: C.narrow.rest,
    ∃ q ∈ executeShape.range C.sp :: C.rest, Part r q := by
  simp only [ExecuteCall.rest, ExecuteCall.narrow, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, List.mem_cons_self, .refl⟩, ⟨_, by simp, .refl⟩,
    ⟨_, List.mem_cons_self, empty_part _ _⟩⟩

/-- The narrow call of a tapscript has the setting of the call. -/
theorem ExecuteSetting.narrow (world : ExecuteSetting p H lib S base start C)
    (tap : C.version = 3#64) : ExecuteSetting p H lib S base start C.narrow := by
  have fixed := world.fixed
  have input := world.input
  have err : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
  refine ⟨⟨fixed.ses, fixed.frame, fixed.calls, ?_, ?_⟩, world.linked, world.interpreter,
    world.guard, world.back, world.errSome, world.errEven, world.execEven, world.plain,
    ⟨input.script, input.objectOwned, input.owned, ?_, ?_⟩, world.third, world.span, world.most,
    fun other => absurd tap other⟩
  · simp only [ExecuteCall.rest, ExecuteCall.narrow, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact ⟨fixed.inside _ err, empty_part _ _⟩
  · simp only [ExecuteCall.rest, ExecuteCall.narrow, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact ⟨fixed.apart _ err, empty_apart _ _⟩
  · intro r mem
    obtain ⟨q, own, part⟩ := narrow_parts (C := C) r mem
    exact (input.objectClear q own).mono part
  · intro r mem
    obtain ⟨q, own, part⟩ := narrow_parts (C := C) r mem
    exact (input.clear q own).mono part

/-- The narrow call has the entry of the call. -/
theorem ExecuteEntry.narrow (entry : ExecuteEntry p H S base C src rows mine k u) :
    ExecuteEntry p H S base C.narrow src rows mine k u :=
  ⟨entry.pc, entry.link, entry.top, entry.saved, entry.itemsArg, entry.countArg, entry.scriptArg,
    entry.flagsArg, entry.versionArg, entry.checkerArg, entry.execArg, entry.errArg, entry.work⟩

/-- A state of the narrow call is a state of the call. -/
theorem ExecuteStage.widen (h : ExecuteStage H S base start C.narrow mine k m vals out cap rows) :
    ExecuteStage H S base start C mine k m vals out cap rows := by
  obtain ⟨⟨cells, work, news, trail, listed⟩, stack, even⟩ := h
  exact ⟨⟨cells, work, news, trail.parts (narrow_parts (C := C)), listed⟩, stack, even⟩

/-- So is its end. -/
theorem ExecuteDone.widen (done : ExecuteDone p H S base start C.narrow mine k value status v) :
    ExecuteDone p H S base start C mine k value status v := by
  obtain ⟨site, value, status, work, news, trail⟩ := done
  exact ⟨site, value, status, work, news, trail.parts (narrow_parts (C := C))⟩

/-- In a state of the narrow call the execution data has its bytes from the
start. -/
theorem ExecuteStage.kept (h : ExecuteStage H S base start C.narrow mine k m vals out cap rows)
    (fixed : ExecuteFixed p H lib S base C) (own : H.Owned start C.exec C.execSize)
    (gap : Apart (C.exec, C.execSize) (C.err, 4)) :
    ∀ x, Hits (C.exec, C.execSize) x → m x = start x := by
  obtain ⟨news, trail, -⟩ := h.state.trail
  have exec : (C.exec, C.execSize) ∈ C.rest := by simp [ExecuteCall.rest]
  intro x hit
  refine (trail.keeps x (Heap.Owned.hit (r := (C.exec, C.execSize)) own hit) ?_).1
  refine outside_iff.mpr fun r mem other => ?_
  simp only [ExecuteCall.rest, ExecuteCall.narrow, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact fixed.apart _ exec x other hit
  · exact gap x hit other
  · exact absurd other (Nat.not_lt_zero _)

end BtcLean.Impl.ISA.RV64.CoreWitness
