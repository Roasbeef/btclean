import BtcLean.Impl.ISA.X86.CoreTapscriptFrom
import BtcLean.Impl.ISA.X86.InterpreterTapBytes
import BtcLean.Impl.ISA.X86.InterpreterTapNumber

/-!
  # A tapscript from the call of EvalScript in x86-64 ExecuteWitnessScript

  At offset 760 ExecuteWitnessScript calls EvalScript with the stack, the
  script, the checker and the execution data. For a tapscript the run of the
  general loop gives the result of the reference interpreter, once the
  checker objects and the budget are in the execution data at the entry of
  ExecuteWitnessScript. A tapscript that stops at a number that is too long
  also needs the C++ exception runtime.

  Checked claims:
  * `runTap`: the call of EvalScript for a tapscript has the result of the
    reference, and afterwards the variables are the same.
  * `EvalFrom.of_tapscript`: this gives the premise of the tapscript path,
    with five requests for each byte of the script.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (EvalCall EvalDone EvalAround EvalEntry EvalFixed
  TapEntry TapSigning Services TimelockArgs verdictWord statusOf tapscriptNeed
  evalTapscriptEvery Throws)
open BtcLean.Impl.ISA.X86.ScriptHash (ScriptInput spendValue spendStatus)
open BtcLean.Impl.ISA.X86.Witness
open BtcLean.Script (Context ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out : Word} {C : ExecuteCall} {g : Nat → Word}
  {mine blocks : List (Word × Nat)} {k cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {table tx cache : Word} {ctx : CheckContext} {c : Context}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {P : SchnorrPlaces} {input : TxIn} {output : TxOut} {annex : Option (List UInt8)}
  {leaf : Hash256} {weight : Int} {E₀ : EvalCall} {items : List (List UInt8)}

/-- The parameters of the EvalScript call for a tapscript, with the hash of
the output that SINGLE signs. -/
def _root_.BtcLean.Impl.ISA.X86.Witness.ExecuteCall.tapEval (C : ExecuteCall) (g : Nat → Word)
    (blocks : List (Word × Nat)) (single : Option (List UInt8)) : EvalCall where
  sp := C.sp + 18446744073709549744#64
  g := g
  back := executeEntry + 803
  guard := C.guard
  vec := C.sp + 64#64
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
  single := single

/-- The call has the given output hash. -/
private theorem tapEval_single {σ : Option (List UInt8)} : (C.tapEval g blocks σ).single = σ :=
  rfl

/-- The range of the callee's frame. -/
private theorem range_eq {σ : Option (List UInt8)} :
    (C.tapEval g blocks σ).range = (C.sp + 18446744073709483984#64, 67616) := by
  change (C.sp + 18446744073709549744#64 - BitVec.ofNat 64 65760, _) = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The slots that the call may change. -/
private def evalSlots : List (Word × Nat) := [(18446744073709483984#64, 67616), (64#64, 24)]

/-- Each range that the call may change is a slot, a range of the caller or
a block. -/
private theorem eval_range {σ : Option (List UInt8)} {r : Word × Nat}
    (mem : r ∈ (C.tapEval g blocks σ).ranges) :
    r ∈ spots C.sp evalSlots ∨ r ∈ C.rest ∨ r ∈ blocks := by
  rw [EvalCall.ranges, range_eq] at mem
  simp only [ExecuteCall.tapEval, List.mem_cons] at mem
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
theorem runTap (world : ExecuteSetting p H lib S base start fs C)
    (services : Services p H lib S base encode pair) (tap : c.sigVersion = .tapscript)
    (flagsIs : C.flags = Eval.Consensus.argument c.flags) (version : C.version = 3#64)
    (sized : C.execSize = 121) (codeIs : C.code = c.script)
    (timelock : TimelockArgs p H S base C.checker table tx ctx)
    (lockTime : c.checker.checkLockTime = ctx.checkLockTime)
    (sequence : c.checker.checkSequence = ctx.checkSequence)
    (objects : TapSigning p H lib S base start E₀ P ctx input output annex leaf c encode)
    (tapped : TapEntry start E₀ weight) (checkerIs : E₀.checker = C.checker)
    (execIs : E₀.exec = C.exec) (errIs : E₀.err = C.err) (nonneg : 0 ≤ weight)
    (bounded : weight < 2 ^ 63)
    (h : ExecuteStage H S base start C mine (k + tapscriptNeed 5 C.code.length) u.mem C.cells
      out cap rows)
    (kept : ∀ x, Hits (C.exec, C.execSize) x → u.mem x = start x) (few : rows.length ≤ 1000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight C.code (stackItems rows) =
      .error .invalidNumber → Throws p H lib S base)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (pc : u.pc = executeEntry + 760) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp) (frame : u.regs 5 = C.sp + 144#64) (script : u.regs 14 = C.script)
    (next : ∀ v out cap rows', v.pc = executeEntry + 803 → v.fsBase = fs →
      v.directionFlag = false → v.regs 4 = C.sp + 18446744073709551600#64 →
      v.regs 5 = C.sp + 144#64 →
      (v.regs 0).truncate 8 = (verdictWord (Script.eval c.flags c.sigVersion c.checker weight
        C.code (stackItems rows))).truncate 8 →
      readLE v.mem C.err 4 = statusOf (Script.eval c.flags c.sigVersion c.checker weight C.code
        (stackItems rows)) →
      (∀ stack, Script.eval c.flags c.sigVersion c.checker weight C.code (stackItems rows) =
        .ok stack → stackItems rows' = stack) →
      (∀ row ∈ rows', row.bytes.length ≤ 520) →
      ExecuteStage H S base start C mine k v.mem C.cells out cap rows' → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have code := world.linked.work fixed.ses h.state.work
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r7, r6, r2, r1, r8, r9, keep, pushed⟩ :=
    runCall (f := f) (fs := fsV) code fixed.room top frame (exec := C.exec) (checker := C.checker)
      (err := C.err) (flags := C.flags) (fun v mem => h.state.cells v (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        simp only [ExecuteCall.cells, List.mem_cons, List.not_mem_nil, or_false]
        tauto)) world.flagsWord world.versionWord
  have h1 := h.changes (rs := []) (os := [(18446744073709551592#64, 16)]) fixed keep (by simp)
    (by decide) (by decide) (h.state.cells.changes keep (spots_apart (by
      simp only [ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide)))
  obtain ⟨names, trail, listed⟩ := h1.state.trail
  have slots {os : List (Word × Nat)} (fit : executeShape.Fits os) (r : Word × Nat)
      (mem : r ∈ spots C.sp os) : Part r (executeShape.range C.sp) := executeShape.slots fit r mem
  have scriptIn := world.input.later
      (qs := (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).ranges) trail
    fun q mem => by
      rcases eval_range mem with mem | mem | mem
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, slots (by decide) q mem⟩
      · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ mem), .refl⟩
      · exact ⟨q, List.mem_append_right _ (listed q mem), .refl⟩
  have calleeFrame : Part (C.sp + 18446744073709483984#64, 67624) S :=
    fixed.stacked (os := [(18446744073709483984#64, 67624)]) (by decide) _ (by simp [spots])
  have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
  have execIn : (C.exec, C.execSize) ∈ C.rest := by simp [ExecuteCall.rest]
  have low : C.sp + 18446744073709549744#64 - BitVec.ofNat 64 65760 =
      C.sp + 18446744073709483984#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have apart (r : Word × Nat) (mem : r ∈ C.rest) :
      Apart (C.sp + 18446744073709483984#64, 67616) r ∧ Apart (C.sp + 64#64, 24) r :=
    ⟨(fixed.apart r mem).mono (slots (os := evalSlots) (by decide) _ (by simp [spots, evalSlots])),
      (fixed.apart r mem).mono (slots (os := evalSlots) (by decide) _ (by simp [spots, evalSlots]))⟩
  have size : (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).execSize = C.execSize := by
    rw [sized]
    exact ite_eq_left version
  have outside (x : Word) (hit : Hits (C.exec, C.execSize) x) : t.mem x = start x := by
    refine (keep x (outside_iff.mpr fun r mem other => ?_)).trans (kept x hit)
    simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
    subst mem
    exact (fixed.apart _ execIn) x (slots (os := [(18446744073709551592#64, 16)]) (by decide) _
      (by simp [spots]) x other) hit
  have sameT : ∀ x, Hits (E₀.exec, 121) x → t.mem x = start x := by
    rw [execIs, ← sized]
    exact outside
  have fixedE : EvalFixed p H lib S base t.mem fsV
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) :=
    { ses := fixed.ses
      linked := world.interpreter
      frame := ⟨by
        have := fixed.frame.aligned
        change (C.sp + 18446744073709549744#64).toNat % 16 = 0
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega, by
        change Part (C.sp + 18446744073709549744#64 - BitVec.ofNat 64 65760, _) S
        rw [low]
        exact Part.trans (.head (by decide)) calleeFrame⟩
      guard := world.guard
      user := by change (executeEntry + 803).toNat < 2 ^ 47; decide
      inside := headerSlot fixed
      apart := by
        rw [range_eq]
        exact (show SlotsApart (18446744073709483984#64, 67616) (64#64, 24) by decide).spots
      errInside := fixed.inside _ errIn
      errApart := by
        rw [range_eq]
        exact (apart _ errIn).1
      errVec := (apart _ errIn).2
      errSome := world.errSome
      object := scriptIn.script.object
      objectRead := scriptIn.script.objectRead
      objectOwned := scriptIn.objectOwned
      objectClear := scriptIn.objectClear
      read := scriptIn.script.read
      owned := scriptIn.owned
      clear := scriptIn.clear
      bytes := scriptIn.script.bytes
      sized := (Nat.add_le_add_right scriptIn.script.small 29).trans_lt (by decide)
      small := by
        change C.code.length ≤ (if C.version = 3#64 then 4000000 else 10000)
        simp only [version, ↓reduceIte]
        exact scriptIn.script.small }
  have entry : EvalEntry p H S base fsV (C.tapEval t.regs (stackBlocks out cap rows) E₀.single)
      C.exec out cap rows mine (k + tapscriptNeed 5 C.code.length) t :=
    { pc := pcT
      top := topT.trans (by
        change _ = C.sp + 18446744073709549744#64 + 1848#64
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
      tls := tlsT
      direction := path.direction.trans df
      saved := fun _ _ => rfl
      link := by
        change readLE t.mem (C.sp + 18446744073709549744#64 + 1848#64) 8 = _
        rw [BitVec.add_assoc, show (18446744073709549744#64 : Word) + 1848#64 =
          18446744073709551592#64 by decide]
        exact pushed (_, 8, _) (List.mem_cons_of_mem _ List.mem_cons_self)
      vecArg := r7
      scriptArg := r6.trans script
      flagsArg := by rw [r2]; exact world.flagsWord
      checkerArg := r1
      versionArg := by rw [r8]; exact world.versionWord
      execArg := r9
      execAt := rfl
      errArg := by
        change readLE t.mem (C.sp + 18446744073709549744#64 + 1856#64) 8 = _
        rw [BitVec.add_assoc, show (18446744073709549744#64 : Word) + 1856#64 =
          18446744073709551600#64 by decide]
        exact pushed (_, 8, _) List.mem_cons_self
      frame := by
        change Part (C.sp + 18446744073709549744#64 - BitVec.ofNat 64 65760, _) S
        rw [low]
        exact calleeFrame
      plain := world.plain
      versions := .inr (.inr version)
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
      stack := h1.stack
      short := short
      work := h1.state.work }
  have around : EvalAround p H lib S base t.mem fsV
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) table tx 0 ctx c encode pair :=
    ⟨services, fixedE, flagsIs, by rw [tap]; exact version, timelock, codeIs, lockTime, sequence,
      fun pre => absurd pre (by rw [tap]; decide)⟩
  have objectsT : TapSigning p H lib S base t.mem
      (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) P ctx input output annex leaf c
      encode := objects.bytes sameT checkerIs.symm execIs.symm tapEval_single
  have tappedT : TapEntry t.mem (C.tapEval t.regs (stackBlocks out cap rows) E₀.single) weight :=
    tapped.bytes sameT execIs.symm errIs.symm tapEval_single
  refine .code path (evalTapscriptEvery
    (E := C.tapEval t.regs (stackBlocks out cap rows) E₀.single) (k := k) (mine := mine)
    (rows := rows) (exec := C.exec) (out := out) (cap := cap) around tap
    objectsT (by rwa [wide_zero (few.trans (by decide))]) tappedT nonneg bounded
    (few.trans (by decide)) numbers
    fun v new cap1 rows1 done => ?_)
  obtain ⟨names', trail', listed'⟩ := done.trail
  have fits : executeShape.Fits (cellSlots C.cells) := cells_clear.fits
  have miss : ∀ r ∈ (C.tapEval t.regs (stackBlocks out cap rows) E₀.single).ranges,
      ∀ q ∈ spots C.sp (cellSlots C.cells), Apart r q := by
    intro r mem q mem'
    rcases eval_range mem with mem | mem | mem
    · refine spots_apart (os := evalSlots) (zs := cellSlots C.cells) ?_ r mem q mem'
      simp only [evalSlots, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide
    · exact ((fixed.apart r mem).mono (slots fits q mem')).symm
    · exact (h1.state.away (fixed.stacked fits q mem') r mem).symm
  have site := done.site
  have kept := calleeSaved_all.mp site.kept
  refine next v new cap1 rows1 site.pc site.tls site.direction (site.top.trans (by
    change C.sp + 18446744073709549744#64 + 1856#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd])) (kept.2.1.trans frameT) done.value
    done.status done.items done.short ⟨⟨h1.state.cells.keeps trail'.keeps
      (fun q mem => h1.state.work.owned ⟨S, List.mem_cons_self, fixed.stacked fits q mem⟩) miss,
      done.work, names' ++ names, trail.trans trail' fun q mem => ?_, fun b mem =>
        List.mem_append_left _ (listed' b mem)⟩, done.stack⟩
  rcases eval_range mem with mem | mem | mem
  · exact ⟨_, List.mem_append_left _ List.mem_cons_self, slots (by decide) q mem⟩
  · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ mem), .refl⟩
  · exact ⟨q, List.mem_append_right _ (listed q mem), .refl⟩


/-- The premise of the tapscript path for a tapscript whose checker objects
and budget are in the execution data at the entry of ExecuteWitnessScript. -/
theorem EvalFrom.of_tapscript (services : Services p H lib S base encode pair)
    (tap : c.sigVersion = .tapscript) (flagsIs : C.flags = Eval.Consensus.argument c.flags)
    (version : C.version = 3#64) (sized : C.execSize = 121) (codeIs : C.code = c.script)
    (timelock : TimelockArgs p H S base C.checker table tx ctx)
    (lockTime : c.checker.checkLockTime = ctx.checkLockTime)
    (sequence : c.checker.checkSequence = ctx.checkSequence)
    (objects : TapSigning p H lib S base start E₀ P ctx input output annex leaf c encode)
    (tapped : TapEntry start E₀ weight) (checkerIs : E₀.checker = C.checker)
    (execIs : E₀.exec = C.exec) (errIs : E₀.err = C.err) (nonneg : 0 ≤ weight)
    (bounded : weight < 2 ^ 63)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight C.code items =
      .error .invalidNumber → Throws p H lib S base) :
    EvalFrom p H lib S base start fs C items (tapscriptNeed 5 C.code.length)
      (Script.eval c.flags c.sigVersion c.checker weight C.code items) := by
  intro mine k out cap rows u post world h kept same few short pc tls df top frame script next
  subst same
  exact runTap world services tap flagsIs version sized codeIs timelock lockTime sequence objects
    tapped checkerIs execIs errIs nonneg bounded h kept few numbers short pc tls df top frame
    script fun v _ _ _ pc tls df top frame value code left short h =>
      executeVerdict world h short pc tls df top frame value code left next

end BtcLean.Impl.ISA.X86.CoreTapscript
