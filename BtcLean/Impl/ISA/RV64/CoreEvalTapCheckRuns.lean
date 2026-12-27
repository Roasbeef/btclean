import BtcLean.Impl.ISA.RV64.CoreEvalOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalRestart
import BtcLean.Impl.ISA.RV64.CoreEvalResume
import BtcLean.Impl.ISA.RV64.CoreEvalShort
import BtcLean.Impl.ISA.RV64.CoreEvalTapOperands

/-!
  # OP_CHECKSIG and OP_CHECKSIGVERIFY in a tapscript on RV64

  The handler checks one Schnorr signature with the checker of the input and
  lowers the budget in the execution data. The proof restarts the state of
  the interpreter twice: before the handler, with the execution data among
  the blocks that may change, and behind the call, without it. The second
  restart shows that the rest of the handler keeps the new budget.

  Checked claims:
  * `held_after`: the execution data carries over to a restarted state.
  * `tapCheckRun`: OP_CHECKSIG and OP_CHECKSIGVERIFY have the contract that
    the loop asks for in a tapscript call whose checker objects are
    `TapSigning`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (Context ExecState Opcode CheckContext)
open BtcLean.Script.Interpreter (checkSignature encodeBool)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)}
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

/-- OP_CHECKSIG and OP_CHECKSIGVERIFY in a tapscript. The handler needs two
requests for the answer on the stack. -/
theorem tapCheckRun {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64}
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (verify : Bool) :
    OpcodeRun p H lib S base start E c mine 2 (if verify then 0xad else 0xac) := by
  intro k data next s L u post at_ _ done
  obtain ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ := L
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right fun cond => absurd cond (by cases verify <;> decide)
  have between := at_.between.less (k := k + 2) (by omega)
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
  have site : EvalSite (E.during s ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩)
      (evalEntry + 2240) u := by
    have site := at_.site
    cases verify <;> exact site
  have few := at_.few
  rw [← items, stackItems_length] at few
  have named : (if verify then (0xad : UInt8) else 0xac).toNat = 0xac ∨
      (if verify then (0xad : UInt8) else 0xac).toNat = 0xad := by
    cases verify <;> decide
  rcases two_rows rows with short | ⟨front, second, row, rfl⟩
  · rw [checkSig_short short items.symm] at done
    refine missingTwo (o := 2240) (between.stage.fixed fixed.during) between.stage.restart short
      (by decide) ⟨site.pc, site.hold⟩ ?_
    intro v r n' old' room' last' out' cap' rows' hold failed status stage
    exact done v r { s with stack := stackItems rows', opCount := n' }
      (Layout.main ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ old' room' last'
        out' cap' rows') hold (FailedAt.exit failed) status
      (between.resume (z := E.cursor) fixed exec rfl stage)
  · have stack := items
    rw [stackItems_snoc, stackItems_snoc] at stack
    rw [checkSig_two stack.symm] at done
    simp only [List.length_append, List.length_singleton] at few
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
      ⟨exec.inside, exec.apart, exec.vec, List.mem_append_left _ List.mem_cons_self, exec.err,
        exec.even⟩
    have objects1 := objects.restart (E' := (E.during s
        ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
        ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) []))
      heldS rfl rfl rfl
    refine tapOperands around1 exec1 tap objects1 (ExecHeld.self heldS) weight h1 (by omega)
      ⟨site.pc, site.hold⟩ at_.opcode ?_
    intro v returned pcV holdV r20V answer opcodeV errs oks heldV stageV
    obtain ⟨news, trailV, ownV⟩ := stageV.trail
    have fixed2 := stageV.fixed fixed1
    have h2 := stageV.restart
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
          { s with
            validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight } :=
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
        (next : Handled p H lib post S base start E mine k (.ok { s with
          stack := stack
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight })) :
        Checking p H lib post S base v.mem (((E.during s
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
          ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) [])
          ).owning (stageBlocks old room out cap (front ++ [second] ++ [row]) []))
          (stackBlocks altOut altCap altRows ++ mine) k s.opCount stack := by
      intro w old' room' last' out' cap' rows' siteW r25 r26 r20 r12 itemsW stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      have joined := between.resumeWith (z := E.cursor)
        (weight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight) fixed exec itemsW
        own stageU fun _ => heldW
      exact next w (Layout.main
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩
          old' room' last' out' cap' rows')
        ⟨siteW.pc, siteW.hold⟩ r25 r26 r20 r12 joined
    have fail (e : Script.ScriptError)
        (next : Handled p H lib post S base start E mine k (.error e)) :
        Failing p H lib post S base v.mem (((E.during s
          ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap, altRows⟩).owning
          ([(E.exec, E.execSize)] ++ stageBlocks old room out cap (front ++ [second] ++ [row]) [])
          ).owning (stageBlocks old room out cap (front ++ [second] ++ [row]) []))
          (stackBlocks altOut altCap altRows ++ mine) k (Spend.statusCode e).toNat := by
      intro w r n' old' room' last' out' cap' rows' hold failed status stageW
      obtain ⟨stageU, heldW⟩ := later w.mem stageW
      exact next w r { s with
          stack := stackItems rows'
          opCount := n'
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight }
        (Layout.main ⟨old, room, last, out, cap, front ++ [second] ++ [row], altOut, altCap,
          altRows⟩ old' room' last' out' cap' rows') hold (FailedAt.exit failed) status
        (between.resumeWith (z := E.cursor) fixed exec rfl own stageU fun _ => heldW)
    cases result : checkSignature c s second.bytes row.bytes with
    | error e =>
      rw [result] at done
      obtain ⟨failed, status⟩ := errs e result
      exact tapAfter (code := (Spend.statusCode e).toNat) around.services.answers fixed2 h2
        (by omega) pcV holdV r20V answer named opcodeV
        (fun yes => absurd (failed.symm.trans yes) (by decide)) fun _ => ⟨status, fail e done⟩
    | ok pair' =>
      obtain ⟨bit, s'⟩ := pair'
      rw [result] at done
      obtain ⟨returned_, byte, eq⟩ := oks bit s' result
      subst eq
      refine tapAfter (code := 0) around.services.answers fixed2 h2 (by omega) pcV holdV r20V
        answer named opcodeV (fun _ => ⟨bit, byte, ?_⟩)
        fun no => absurd (returned_.symm.trans no) (by decide)
      unfold Answering
      cases verify
      · rw [ite_eq_left (by decide)]
        exact finish _ done
      · rw [ite_eq_right (by decide)]
        cases bit
        · exact fail _ done
        · exact finish _ done

end BtcLean.Impl.ISA.RV64.CoreEval
