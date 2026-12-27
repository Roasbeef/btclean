import BtcLean.Impl.ISA.RV64.CoreEvalTapBytes
import BtcLean.Impl.ISA.RV64.CoreEvalTapNumber
import BtcLean.Impl.ISA.RV64.CoreTapscriptFrom

/-!
  # A tapscript from the call of EvalScript in RV64 ExecuteWitnessScript

  ExecuteWitnessScript calls EvalScript with the stack, the script, the
  checker and the execution data. For a tapscript the run of the general
  loop gives the result of the reference interpreter, once the checker
  objects and the budget are in the execution data at the entry of
  ExecuteWitnessScript. A tapscript that stops at a number that is too long
  also needs the C++ exception runtime.

  Checked claims:
  * `runTap`: the call of EvalScript for a tapscript has the result of the
    reference, and afterwards the variables are the same.
  * `EvalFrom.raise`: a run within a cost is a run within any larger cost.
  * `EvalFrom.of_tapscript`: this gives the premise of the tapscript path,
    with 403 requests for each byte of the script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)
open CoreEval hiding Linked
open CoreScriptHash (VerifySite ScriptInput)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The parameters of the EvalScript call for a tapscript, with the hash of
the output that SINGLE signs. -/
def ExecuteCall.tapEval (C : ExecuteCall) (g : Nat → Word) (blocks : List (Word × Nat))
    (single : Option (List UInt8)) : EvalCall :=
  { C.eval g blocks with single := single }

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out : Word} {C : ExecuteCall} {g : Nat → Word}
  {mine blocks : List (Word × Nat)} {k cap : Nat} {rows : List StackRow}
  {items : List (List UInt8)} {u : State} {post : State → Prop}
  {table tx : Word} {ctx : CheckContext} {c : Context}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {P : SchnorrPlaces} {input : TxIn} {output : TxOut} {annex : Option (List UInt8)}
  {leaf : Hash256} {weight : Int} {E₀ : EvalCall} {σ : Option (List UInt8)}

/-- The call has the given output hash. -/
private theorem tapEval_single : (C.tapEval g blocks σ).single = σ := rfl

/-- The range of the callee's frame. -/
private theorem range_eq : (C.tapEval g blocks σ).range =
    (C.sp + 18446744073709484096#64, 67520) := by
  change (C.sp + 18446744073709549872#64 - BitVec.ofNat 64 65776, _) = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The slots that the call may change. -/
private def evalSlots : List (Word × Nat) := [(18446744073709484096#64, 67520), (32#64, 24)]

/-- Each range that the call may change is a slot, a range of the caller or
a block. -/
private theorem eval_range {r : Word × Nat} (mem : r ∈ (C.tapEval g blocks σ).ranges) :
    r ∈ spots C.sp evalSlots ∨ r ∈ C.rest ∨ r ∈ blocks := by
  rw [EvalCall.ranges, range_eq] at mem
  simp only [ExecuteCall.tapEval, ExecuteCall.eval, List.mem_cons] at mem
  simp only [evalSlots, spots, ExecuteCall.rest, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases mem with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr h)

/-- The call of EvalScript for a tapscript with the state of
ExecuteWitnessScript around it. The checker objects and the budget are those
of a call `E₀` with the same checker, execution data and status word. -/
theorem runTap (world : ExecuteSetting p H lib S base start C)
    (services : Services p H lib S base encode pair) (tap : c.sigVersion = .tapscript)
    (flagsIs : C.flags = X86.Eval.Consensus.argument c.flags) (version : C.version = 3#64)
    (sized : C.execSize = 121) (codeIs : C.code = c.script)
    (timelock : TimelockArgs p H S base C.checker table tx ctx)
    (lockTime : c.checker.checkLockTime = ctx.checkLockTime)
    (sequence : c.checker.checkSequence = ctx.checkSequence)
    (objects : TapSigning p H lib S base start E₀ P ctx input output annex leaf c encode)
    (tapped : TapEntry start E₀ weight) (checkerIs : E₀.checker = C.checker)
    (execIs : E₀.exec = C.exec) (errIs : E₀.err = C.err) (nonneg : 0 ≤ weight)
    (bounded : weight < 2 ^ 63)
    (h : ExecuteStage H S base start C mine (k + tapscriptNeed 402 C.code.length) u.mem C.cells
      out cap rows)
    (kept : ∀ x, Hits (C.exec, C.execSize) x → u.mem x = start x) (few : rows.length ≤ 1000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight C.code (stackItems rows) =
      .error .invalidNumber → Throws p H lib S base)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (site : VerifySite C.main (executeEntry + 494) u)
    (next : ∀ v out cap rows', VerifySite C.main (executeEntry + 516) v →
      v.regs 10 = verdictWord (Script.eval c.flags c.sigVersion c.checker weight C.code
        (stackItems rows)) →
      readLE v.mem C.err 4 = statusOf (Script.eval c.flags c.sigVersion c.checker weight C.code
        (stackItems rows)) →
      (∀ stack, Script.eval c.flags c.sigVersion c.checker weight C.code (stackItems rows) =
        .ok stack → stackItems rows' = stack) →
      (∀ row ∈ rows', row.bytes.length ≤ 520) →
      ExecuteStage H S base start C mine k v.mem C.cells out cap rows' → Served p lib post v) :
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
  have scriptIn := world.input.later
      (qs := (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).ranges) trail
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
  have size : (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).execSize = C.execSize := by
    rw [sized]
    exact ite_eq_left version
  have outside (x : Word) (hit : Hits (E₀.exec, 121) x) : t.mem x = start x := by
    rw [execIs, ← sized] at hit
    rw [sameT]
    exact kept x hit
  have caller : EvalCaller p H lib S base t.mem C.cell
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) :=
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
      objectEven := scriptIn.script.even
      object := scriptIn.script.object
      objectRead := scriptIn.script.objectRead
      objectOwned := scriptIn.objectOwned
      objectClear := scriptIn.objectClear
      read := scriptIn.script.read
      owned := scriptIn.owned
      clear := scriptIn.clear
      bytes := scriptIn.script.bytes
      sized := (Nat.add_le_add_right scriptIn.script.small 29).trans_lt (by decide)
      third := world.third
      span := world.span
      most := world.most }
  have fixedE : EvalFixed p H lib S base t.mem C.cell
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) :=
    { caller with
      small := by
        change C.code.length ≤ (if C.version = 3#64 then 4000000 else 10000)
        rw [ite_eq_left version]
        exact scriptIn.script.small }
  have entry : EvalEntry p H S base (C.tapEval t.regs (stackBlocks out cap rows) E₀.single)
      C.exec out cap rows mine (k + tapscriptNeed 402 C.code.length) t :=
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
      versions := .inr (.inr version)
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
      work := h.state.work }
  have around : EvalAround p H lib S base t.mem C.cell
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) table tx 0 ctx c encode pair :=
    ⟨services, fixedE, flagsIs, by rw [tap]; exact version, timelock, codeIs, lockTime, sequence,
      fun pre => absurd pre (by rw [tap]; decide)⟩
  have objectsT : TapSigning p H lib S base t.mem
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) P ctx input output annex leaf c
      encode := objects.bytes outside checkerIs.symm execIs.symm tapEval_single
  have tappedT : TapEntry t.mem (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) weight :=
    tapped.bytes outside execIs.symm errIs.symm tapEval_single
  refine .code path (evalTapscriptEvery
    (E := C.tapEval t.regs (stackBlocks out cap rows) E₀.single) (k := k) (mine := mine)
    (rows := rows) (exec := C.exec) (out := out) (cap := cap) around tap
    objectsT (by rwa [wide_zero (few.trans (by decide))]) tappedT nonneg bounded
    (few.trans (by decide)) numbers
    fun v new cap1 rows1 done => ?_)
  obtain ⟨names', trail', listed'⟩ := done.trail
  have fits : executeShape.Fits (cellSlots C.cells) := execute_clear.fits
  have miss : ∀ r ∈ (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).ranges,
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
    rwa [show (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).sp + 1744#64 = C.sp
      from back] at this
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

namespace BtcLean.Impl.ISA.RV64.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Context ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)
open CoreEval hiding Linked
open CoreSpend hiding Linked
open CoreWitness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {C : ExecuteCall} {items : List (List UInt8)} {need cost : Nat}
  {result : Except ScriptError (List (List UInt8))}
  {table tx : Word} {ctx : CheckContext} {c : Context}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {P : SchnorrPlaces} {input : TxIn} {output : TxOut} {annex : Option (List UInt8)}
  {leaf : Hash256} {weight : Int} {E₀ : EvalCall}

/-- A run within the cost `need` is a run within any larger cost. -/
theorem EvalFrom.raise (runs : EvalFrom p H lib S base start C items need result)
    (le : need ≤ cost) : EvalFrom p H lib S base start C items cost result := by
  intro mine k out cap rows u post world h kept same few short site next
  rw [show k + cost = k + (cost - need) + need by omega] at h
  exact runs world h kept same few short site fun v done =>
    next v { done with work := done.work.fewer }

/-- The premise of the tapscript path for a tapscript whose checker objects
and budget are in the execution data at the entry of ExecuteWitnessScript. -/
theorem EvalFrom.of_tapscript (services : Services p H lib S base encode pair)
    (tap : c.sigVersion = .tapscript)
    (flagsIs : C.flags = X86.Eval.Consensus.argument c.flags) (version : C.version = 3#64)
    (sized : C.execSize = 121) (codeIs : C.code = c.script)
    (timelock : TimelockArgs p H S base C.checker table tx ctx)
    (lockTime : c.checker.checkLockTime = ctx.checkLockTime)
    (sequence : c.checker.checkSequence = ctx.checkSequence)
    (objects : TapSigning p H lib S base start E₀ P ctx input output annex leaf c encode)
    (tapped : TapEntry start E₀ weight) (checkerIs : E₀.checker = C.checker)
    (execIs : E₀.exec = C.exec) (errIs : E₀.err = C.err) (nonneg : 0 ≤ weight)
    (bounded : weight < 2 ^ 63)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight C.code items =
      .error .invalidNumber → Throws p H lib S base) :
    EvalFrom p H lib S base start C items (tapscriptNeed 402 C.code.length)
      (Script.eval c.flags c.sigVersion c.checker weight C.code items) := by
  intro mine k out cap rows u post world h kept same few short site next
  subst same
  exact runTap world services tap flagsIs version sized codeIs timelock lockTime sequence objects
    tapped checkerIs execIs errIs nonneg bounded h kept few numbers short site
    fun v _ _ _ site value code left short h =>
      executeVerdict world h short site value code left next

end BtcLean.Impl.ISA.RV64.CoreTapscript
