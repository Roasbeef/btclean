import BtcLean.Impl.ISA.X86.InterpreterCheckPushCode
import BtcLean.Impl.ISA.X86.InterpreterCheckVerify
import BtcLean.Impl.ISA.X86.InterpreterOpcode
import BtcLean.Impl.ISA.X86.InterpreterRestart
import BtcLean.Impl.ISA.X86.InterpreterResume
import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterTapOperands
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # OP_CHECKSIG and OP_CHECKSIGVERIFY in a tapscript on x86-64

  The handler checks one Schnorr signature with the checker of the input and
  lowers the budget in the execution data. The proof restarts the state of
  the interpreter twice: before the handler, with the execution data among
  the blocks that may change, and behind the call, without it. The second
  restart shows that the rest of the handler keeps the new budget.

  Checked claims:
  * `EvalSite.move`, `held_after`: the registers of the loop and the
    execution data carry over to a restarted state.
  * `tapCheckRun`: OP_CHECKSIG and OP_CHECKSIGVERIFY have the contract that
    the loop asks for in a tapscript call whose checker objects are
    `TapSigning`.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode CheckContext)
open BtcLean.Script.Interpreter (checkSignature encodeBool)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {P : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context}
  {encode : Point → Vector UInt8 64}

/-- The reference CHECKSIG and CHECKSIGVERIFY with two operands. -/
private theorem checkSig_two {verify : Bool} {s : ExecState} {front : List StackRow}
    {second row : StackRow} (stack : s.stack = row.bytes :: second.bytes :: stackItems front) :
    Script.Interpreter.checkSig c verify s =
      match checkSignature c s second.bytes row.bytes with
      | .ok (bit, s') =>
        if verify then
          if bit then .ok { s' with stack := stackItems front } else .error .checkSigVerify
        else .ok { s' with stack := encodeBool bit :: stackItems front }
      | .error e => .error e := by
  unfold Script.Interpreter.checkSig
  rw [stack]
  dsimp only
  cases h : checkSignature c s second.bytes row.bytes with
  | ok r =>
    obtain ⟨b, s'⟩ := r
    cases verify <;> cases b <;> simp [bind, Except.bind]
  | error e => simp [bind, Except.bind]

/-- The registers of the loop name only the frame and the script object. -/
theorem EvalSite.move {E' : EvalCall} {pc : Word} {v : State} (site : EvalSite fs E pc v)
    (sp : E'.sp = E.sp) (script : E'.script = E.script) : EvalSite fs E' pc v :=
  ⟨site.pc, sp ▸ site.top, sp ▸ site.frame, script ▸ site.script, site.tls, site.direction⟩

/-- The reference CHECKSIG with fewer than two operands. -/
private theorem checkSig_short {verify : Bool} {s : ExecState} {rows : List StackRow}
    (few : rows.length ≤ 1) (stack : s.stack = stackItems rows) :
    Script.Interpreter.checkSig c verify s = .error .invalidStackOperation := by
  unfold Script.Interpreter.checkSig
  rw [stack]
  match rows, few with
  | [], _ => rfl
  | [_], _ => rfl

/-- The execution data survives the steps of a restarted state that change
only the frame, the script stack, the status and the blocks of the stage. -/
theorem held_after {k : Nat} {rs mine' : List (Word × Nat)} {single : Option (List UInt8)}
    {s : ExecState} (exec : EvalExec S E) (tap : E.version = 3#64)
    (work : HeapWork H S base m (rs ++ mine') k)
    (keep : H.Keeps (E.range :: (E.vec, 24) :: (E.err, 4) :: rs) m heap)
    (held : ExecHeld start m E.exec single s) : ExecHeld start heap E.exec single s := by
  have size : E.execSize = 121 := ite_eq_left tap
  have inside := exec.inside
  have apart := exec.apart
  have vec := exec.vec
  have err := exec.err tap
  rw [size] at inside apart vec err
  refine held.keeps keep (work.owned (r := (E.exec, 121)) ⟨S, List.mem_cons_self, inside⟩)
    fun r mem => ?_
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | mem
  · exact apart
  · exact vec.symm
  · exact err.symm
  · exact (work.away r (List.mem_append_left _ mem)).mono_right inside

/-- Behind the call the code pushes the answer and goes to the size check. -/
private theorem going_answered {k n : Nat} {rest : List (List UInt8)} {bit : Bool}
    {post : State → Prop} (fixed : EvalFixed p H lib S base start fs E)
    (next : Going p H lib post S base start fs E mine k n (encodeBool bit :: rest)) :
    Answered p H lib post S base start fs E mine k n (word 0xac) rest (.ok bit) := by
  intro v old room last out cap rows ptr site _ code items stage
  have linked := fixed.linked.work fixed.ses stage.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨-, t, path, pcT, tlsT, regs, same⟩ :=
    site.arrives (checkEnd linked room' site.frame code)
  exact .code path (next t old room last out cap _ ⟨pcT, regs ▸ site.top, regs ▸ site.frame,
    regs ▸ site.script, tlsT, path.direction.trans site.direction⟩
    (by rw [stackItems_snoc, items]) (same.symm ▸ stage))

/-- Behind the call CHECKSIGVERIFY drops a true answer or fails. -/
private theorem verified_answered {k n : Nat} {rest : List (List UInt8)} {bit : Bool}
    {post : State → Prop} (fixed : EvalFixed p H lib S base start fs E)
    (next : Verified p H lib post S base start fs E mine k n rest (.ok bit)) :
    Answered p H lib post S base start fs E mine k n (word 0xad) rest (.ok bit) := by
  intro v old room last out cap rows ptr site bitAt code items stage
  have linked := fixed.linked.work fixed.ses stage.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := stage.cells _ mem
  obtain ⟨-, t, path, rest⟩ := site.arrives (checkVerifyEnd linked room' site.top site.frame
    bitAt code (cell 152#64 8 E.err (by simp [EvalCall.cells]))
    (cell 320#64 8 E.altFirst (by simp [EvalCall.cells]))
    (cell 328#64 8 E.altLast (by simp [EvalCall.cells])) fixed.errSome (err_write fixed))
  refine .code path ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    exact Failing.next (j := 0) next fixed stage (site.script ▸ rest)
      (path.direction.trans site.direction) (by decide)
  · simp only [↓reduceIte] at rest
    obtain ⟨pcT, tlsT, regs, same⟩ := rest
    exact verifyPop fixed (same.symm ▸ stage) ⟨pcT, regs ▸ site.top, regs ▸ site.frame,
      regs ▸ site.script, tlsT, path.direction.trans site.direction⟩ (items ▸ next)

/-- OP_CHECKSIG and OP_CHECKSIGVERIFY in a tapscript. The handler needs one
request for the answer on the stack. -/
theorem tapCheckRun {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64}
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (verify : Bool) :
    OpcodeRun p H lib S base start fs E c mine 1 (if verify then 0xad else 0xac) := by
  intro k data next s L u post at_ _ done
  obtain ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ := L
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right fun cond => absurd cond (by cases verify <;> decide)
  have between := at_.between.less (k := k + 1) (by omega)
  have items := between.items
  have payload : last = data := at_.payload
  subst payload
  have handled : Spend.handle c (if verify then 0xad else 0xac) last next s =
      Script.Interpreter.checkSig c verify s := by
    rw [Spend.handle, ite_eq_left live]
    cases verify <;> rfl
  rw [handled] at done
  have fixed := around.fixed
  have exec := at_.exec
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have weight := at_.budget tap3
  have heldS := between.held tap3
  have site : EvalSite fs E (evalEntry + 3420) u := by
    have site := at_.site
    cases verify <;> exact site
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · rw [checkSig_short few items.symm] at done
    refine missingTwo (o := 3420) (between.stage.fixed fixed.during) between.stage.restart few
      (by decide) (site.move rfl rfl) ?_
    intro v n' old' room' last' out' cap' rows' siteV r13 r15 r14 status stage
    exact done v _ (Layout.main ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ old'
        room' last' out' cap' rows')
      (.inl ⟨(siteV.move rfl rfl), r13⟩) r15 r14 status
      (between.resume (z := E.cursor) fixed exec rfl stage)
  · have stack := items
    rw [stackItems_snoc, stackItems_snoc] at stack
    rw [checkSig_two stack.symm] at done
    have own1 : ∀ b ∈ [(E.exec, E.execSize)], b ∈ (E.during s
        ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).blocks :=
        by
      intro b mem
      rw [List.mem_singleton.mp mem]
      exact exec.listed
    have fixed1 := between.stage.fixedWith fixed.during own1
    have h1 := between.stage.restartWith [(E.exec, E.execSize)]
    have around1 := around.owning fixed1
    have exec1 : EvalExec S ((E.during s
        ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
        ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) [])) :=
      ⟨exec.inside, exec.apart, exec.vec, List.mem_append_left _ List.mem_cons_self, exec.err⟩
    have objects1 := objects.restart (E' := (E.during s
        ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
        ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) []))
      heldS rfl rfl rfl
    refine tapOperands around1 exec1 tap objects1 (ExecHeld.self heldS) weight h1
      (site.move rfl rfl) at_.opcode ?_
    intro v returned callV answer opcodeV errs oks heldV stageV
    obtain ⟨news, trailV, ownV⟩ := stageV.trail
    have fixed2 := stageV.fixed fixed1
    have h2 := stageV.restart
    have frame : u.regs 5 = E.sp + 1840#64 := site.frame
    have script : u.regs 12 = E.script := site.script
    have later (w : Memory) {n' old' room' last' out' cap' rows'}
        (stageW : Stage H S base v.mem (((E.during s
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
          ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) [])
          ).owning (stageBlocks old room out cap (front ++ [second] ++ [row]) []))
          (stackBlocks altOut altCap altRows ++ mine) k w n' old' room' last' out' cap' rows' []) :
        Stage H S base u.mem (((E.at_ E.cursor).during s
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
          ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) []))
          (stackBlocks altOut altCap altRows ++ mine) k w n' old' room' last' out' cap' rows' [] ∧
        ExecHeld start w E.exec E.single
          { s with validationWeight := TapCheckSig.budgetAfter second.bytes s.validationWeight } :=
        by
      obtain ⟨_, trailW, -⟩ := stageW.trail
      exact ⟨Stage.resume trailV (fun b mem => .inr (ownV b mem)) stageW,
        ExecHeld.rebase (held_after exec tap3 stageV.work trailW.keeps heldV) heldS⟩
    have own : ∀ b ∈ [(E.exec, E.execSize)] ++
        stageBlocks old room out cap (front ++ [second] ++ [row]) [],
        b ∈ stageBlocks old room out cap (front ++ [second] ++ [row]) [] ∨
          b = (E.exec, E.execSize) := by
      intro b mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inr (List.mem_singleton.mp mem)
      · exact .inl mem
    have finish (stack : List (List UInt8))
        (next : Handled p H lib post S base start fs E mine k (.ok { s with
          stack := stack
          validationWeight := TapCheckSig.budgetAfter second.bytes s.validationWeight })) :
        Checking p H lib post S base v.mem fs (((E.during s
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
          ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) [])
          ).owning (stageBlocks old room out cap (front ++ [second] ++ [row]) []))
          (stackBlocks altOut altCap altRows ++ mine) k s.opCount stack := by
      intro w old' room' last' out' cap' rows' siteW r13 r15 r2 itemsW stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      have joined := between.resumeWith (z := E.cursor)
        (weight := TapCheckSig.budgetAfter second.bytes s.validationWeight) fixed exec itemsW own
        stageU fun _ => heldW
      exact next w (Layout.main
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩
          old' room' last' out' cap' rows')
        (siteW.move rfl rfl) r13 r15 r2 joined
    have fail (e : Script.ScriptError)
        (next : Handled p H lib post S base start fs E mine k (.error e)) :
        Failing p H lib post S base v.mem fs (((E.during s
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
          ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) [])
          ).owning (stageBlocks old room out cap (front ++ [second] ++ [row]) []))
          (stackBlocks altOut altCap altRows ++ mine) k (Spend.statusCode e).toNat := by
      intro w n' old' room' last' out' cap' rows' siteW r13 r15 r14 statusW stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      exact next w _ (Layout.main
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩
          old' room' last' out' cap' rows')
        (.inl ⟨(siteW.move rfl rfl), r13⟩) r15 r14 statusW
        (between.resumeWith (z := E.cursor) fixed exec rfl own stageU fun _ => heldW)
    cases result : checkSignature c s second.bytes row.bytes with
    | error e =>
      rw [result] at done
      obtain ⟨failed, status⟩ := errs e result
      exact checkAfter (c := (Spend.statusCode e).toNat) around.services.answers fixed2 h2 callV
        frame script answer opcodeV (fun yes => absurd (failed.symm.trans yes) (by decide))
        fun _ => ⟨status, fail e done⟩
    | ok pair' =>
      obtain ⟨bit, s'⟩ := pair'
      rw [result] at done
      obtain ⟨returned_, byte, eq⟩ := oks bit s' result
      subst eq
      refine checkAfter (c := 0) around.services.answers fixed2 h2 callV frame script answer
        opcodeV (fun _ => ⟨bit, byte, ?_⟩) fun no => absurd (returned_.symm.trans no) (by decide)
      cases verify
      · exact going_answered fixed2 (Checking.going fixed2 (finish _ done))
      · refine verified_answered fixed2 ?_
        cases bit
        · exact fail _ done
        · exact finish _ done

end BtcLean.Impl.ISA.X86.Interpreter
