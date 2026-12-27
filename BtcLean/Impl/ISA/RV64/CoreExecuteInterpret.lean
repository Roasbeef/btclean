import BtcLean.Impl.ISA.RV64.CoreEvalRuns
import BtcLean.Impl.ISA.RV64.CoreExecuteRunCode
import BtcLean.Impl.ISA.RV64.CoreExecuteStage
import BtcLean.Impl.ISA.RV64.CoreScriptHashInput

/-!
  # ExecuteWitnessScript runs its script on RV64

  EvalScript works on the script stack of ExecuteWitnessScript. It takes the
  script, the checker and the status word of the caller.

  Checked claims:
  * The call meets the conditions of EvalScript.
  * Afterwards the variables are the same and the stack is the result.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)
open CoreEval hiding Linked
open CoreScriptHash (VerifySite ScriptInput)
open CoreSpend hiding Linked
open StackBlock (spots)

/-- What the caller of ExecuteWitnessScript provides. The memory `start` is
the one at the entry. -/
structure ExecuteSetting (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (C : ExecuteCall) : Prop where
  /-- The storage functions, the stack and the frame. -/
  fixed : ExecuteFixed p H lib S base C
  /-- The witness functions are mapped. -/
  linked : Linked p base
  /-- So is the interpreter. -/
  interpreter : CoreEval.Linked p base
  /-- The stack guard. -/
  guard : readLE base C.cell 8 = C.guard
  /-- The return address is even. -/
  back : C.back.toNat % 2 = 0
  /-- The status pointer is not null. -/
  errSome : C.err ≠ 0
  /-- The status word is aligned. -/
  errEven : C.err.toNat % 4 = 0
  /-- So is the execution data. -/
  execEven : C.exec.toNat % 8 = 0
  /-- The flag for minimal pushes is off. -/
  plain : C.flags &&& 64#64 = 0
  /-- The script. -/
  input : ScriptInput p H start (executeShape.range C.sp :: C.rest) C.script C.data C.code 4000000
  /-- The constant for the length of a vector. -/
  third : StaticWord p H S base thirdAt 8 third
  /-- The constant for the distance between two headers. -/
  span : StaticWord p H S base spanAt 8 spanThird
  /-- The largest number of elements of the script stack. -/
  most : StaticWord p H S base mostAt 8 most
  /-- Before tapscript the call may change 40 bytes of the execution data. -/
  sized : C.version ≠ 3#64 → C.execSize = 40

/-- The parameters of the EvalScript call. -/
def ExecuteCall.eval (C : ExecuteCall) (g : Nat → Word) (blocks : List (Word × Nat)) :
    EvalCall where
  sp := C.sp + 18446744073709549872#64
  g := g
  back := executeEntry + 516
  guard := C.guard
  vec := C.sp + 32#64
  blocks := (C.exec, C.execSize) :: blocks
  script := C.script
  data := C.data
  code := C.code
  flags := C.flags
  checker := C.checker
  version := C.version
  err := C.err
  exec := C.exec
  cursor := C.data

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out : Word} {C : ExecuteCall} {g : Nat → Word}
  {mine blocks : List (Word × Nat)} {k cap cost : Nat} {rows : List StackRow}
  {items : List (List UInt8)} {u : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The range of the callee's frame. -/
private theorem range_eq : (C.eval g blocks).range = (C.sp + 18446744073709484096#64, 67520) := by
  change (C.sp + 18446744073709549872#64 - BitVec.ofNat 64 65776, _) = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The slots that the call may change. -/
private def evalSlots : List (Word × Nat) := [(18446744073709484096#64, 67520), (32#64, 24)]

/-- Each range that the call may change is a slot, a range of the caller or
a block. -/
private theorem eval_range {r : Word × Nat} (mem : r ∈ (C.eval g blocks).ranges) :
    r ∈ spots C.sp evalSlots ∨ r ∈ C.rest ∨ r ∈ blocks := by
  rw [EvalCall.ranges, range_eq] at mem
  simp only [ExecuteCall.eval, List.mem_cons] at mem
  simp only [evalSlots, spots, ExecuteCall.rest, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases mem with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr h)

/-- The call of EvalScript with the state of ExecuteWitnessScript around it. -/
theorem runItems (world : ExecuteSetting p H lib S base start C)
    (runs : EvalRuns p H lib S base C.cell C.flags C.checker C.version C.code items cost result)
    (old : C.version = 0 ∨ C.version = 1)
    (h : ExecuteStage H S base start C mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items) (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (site : VerifySite C.main (executeEntry + 494) u)
    (next : ∀ v out cap rows, VerifySite C.main (executeEntry + 516) v →
      v.regs 10 = verdictWord result → readLE v.mem C.err 4 = statusOf result →
      (∀ stack, result = .ok stack → stackItems rows = stack) →
      (∀ row ∈ rows, row.bytes.length ≤ 520) →
      ExecuteStage H S base start C mine k v.mem C.cells out cap rows → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have code := world.linked.work fixed.ses h.state.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, holdT, link, sameT, args⟩ := runCall code fixed.room hold
    (h.state.cells (0#64, 8, C.checker) (by simp [ExecuteCall.cells]))
    (h.state.cells (8#64, 8, C.exec) (by simp [ExecuteCall.cells]))
  simp only [Regs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at args
  obtain ⟨a10, a11, a12, a13, a14, a15, a16⟩ := args
  rw [← sameT] at h
  obtain ⟨names, trail, listed⟩ := h.state.trail
  have slots {os : List (Word × Nat)} (fit : executeShape.Fits os) (r : Word × Nat)
      (mem : r ∈ spots C.sp os) : Part r (executeShape.range C.sp) := executeShape.slots fit r mem
  have input := world.input.later (qs := (C.eval t.regs (stackBlocks out cap rows)).ranges) trail
    fun q mem => by
      rcases eval_range mem with mem | mem | mem
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, slots (by decide) q mem⟩
      · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ mem), .refl⟩
      · exact ⟨q, List.mem_append_right _ (listed q mem), .refl⟩
  have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
  have execIn : (C.exec, C.execSize) ∈ C.rest := by simp [ExecuteCall.rest]
  have frame : StackFrame S 65776 1744 (C.sp + 18446744073709549872#64) :=
    fixed.frame.callee (inner := C.sp + 18446744073709549872#64) (taken := 1744) (low := 65776)
      (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide)
      (by decide)
  have back : C.sp + 18446744073709549872#64 + 1744#64 = C.sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have apart (r : Word × Nat) (mem : r ∈ C.rest) :
      Apart (C.sp + 18446744073709484096#64, 67520) r ∧ Apart (C.sp + 32#64, 24) r :=
    ⟨(fixed.apart r mem).mono (slots (os := evalSlots) (by decide) _ (by simp [spots, evalSlots])),
      (fixed.apart r mem).mono (slots (os := evalSlots) (by decide) _ (by simp [spots, evalSlots]))⟩
  have size : (C.eval t.regs (stackBlocks out cap rows)).execSize = C.execSize := by
    have other : C.version ≠ 3#64 := by rcases old with eq | eq <;> rw [eq] <;> decide
    rw [world.sized other]
    exact ite_eq_right other
  refine .code path (runs (E := C.eval t.regs (stackBlocks out cap rows)) (exec := C.exec)
    (mine := mine) (k := k)
    { ses := fixed.ses
      linked := world.interpreter
      frame := frame
      guard := world.guard
      even := by change (executeEntry + 516).toNat % 2 = 0; decide
      inside := headerSlot fixed
      apart := by
        rw [range_eq]
        exact (show SlotsApart (18446744073709484096#64, 67520) (32#64, 24) by decide).spots
      errInside := fixed.inside _ errIn
      errApart := by
        rw [range_eq]
        exact (apart _ errIn).1
      errVec := (apart _ errIn).2
      errSome := world.errSome
      vecEven := fixed.room.even 32#64 8 (by decide)
      errEven := world.errEven
      objectEven := input.script.even
      object := input.script.object
      objectRead := input.script.objectRead
      objectOwned := input.objectOwned
      objectClear := input.objectClear
      read := input.script.read
      owned := input.owned
      clear := input.clear
      bytes := input.script.bytes
      sized := (Nat.add_le_add_right input.script.small 29).trans_lt (by decide)
      third := world.third
      span := world.span
      most := world.most } rfl rfl rfl rfl same
    { pc := pcT
      link := link
      top := (executeRegs holdT).1.trans back.symm
      saved := fun _ _ => rfl
      vecArg := a10
      scriptArg := a11
      flagsArg := a12
      checkerArg := a13
      versionArg := a14
      execArg := a15
      execAt := rfl
      errArg := a16
      plain := world.plain
      versions := old.imp_right .inl
      execEven := world.execEven
      execInside := by
        rw [size]
        exact fixed.inside _ execIn
      execApart := by
        rw [range_eq, size]
        exact (apart _ execIn).1
      execVec := by
        rw [size]
        exact (apart _ execIn).2.symm
      cursor := rfl
      blocks := by
        rw [size]
        exact fun _ mem => mem
      stack := h.stack
      even := h.even
      short := short
      work := h.state.work } fun v new cap1 rows1 done => ?_)
  obtain ⟨names', trail', listed'⟩ := done.trail
  have fits : executeShape.Fits (cellSlots C.cells) := execute_clear.fits
  have miss : ∀ r ∈ (C.eval t.regs (stackBlocks out cap rows)).ranges,
      ∀ q ∈ spots C.sp (cellSlots C.cells), Apart r q := by
    intro r mem q mem'
    rcases eval_range mem with mem | mem | mem
    · refine spots_apart (os := evalSlots) (zs := cellSlots C.cells) ?_ r mem q mem'
      simp only [evalSlots, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide
    · exact ((fixed.apart r mem).mono (slots fits q mem')).symm
    · exact (h.state.away (fixed.stacked fits q mem') r mem).symm
  have site : CallSite C.sp t.regs (executeEntry + 516) v := by
    have := done.site
    rwa [show (C.eval t.regs (stackBlocks out cap rows)).sp + 1744#64 = C.sp from back] at this
  refine next v new cap1 rows1 ⟨site.pc, returnRegs holdT site executeOwn⟩ done.value
    done.status done.items done.short ⟨⟨h.state.cells.keeps trail'.keeps
      (fun q mem => h.state.work.owned ⟨S, List.mem_cons_self, fixed.stacked fits q mem⟩) miss,
      done.work, names' ++ names, trail.trans trail' fun q mem => ?_, fun b mem =>
        List.mem_append_left _ (listed' b mem)⟩, done.stack, done.even⟩
  rcases eval_range mem with mem | mem | mem
  · exact ⟨_, List.mem_append_left _ List.mem_cons_self, slots (by decide) q mem⟩
  · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ mem), .refl⟩
  · exact ⟨q, List.mem_append_right _ (listed q mem), .refl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
