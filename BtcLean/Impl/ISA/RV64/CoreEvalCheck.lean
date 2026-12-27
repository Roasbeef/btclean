import BtcLean.Impl.ISA.RV64.CoreEvalCheckCall
import BtcLean.Impl.ISA.RV64.CoreEvalCheckCode
import BtcLean.Impl.ISA.RV64.CoreEvalCheckPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalEqual

/-!
  # CHECKSIG and CHECKSIGVERIFY on RV64

  Checked claims:
  * `checkSigRuns` and `checkSigVerifyRuns`: both opcodes have the result of
    the reference on every stack that passed the size check. They use at most
    23 requests.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Script.Interpreter (encodeBool)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap op : Nat} {last : List UInt8} {rows : List StackRow}
  {row second : StackRow} {u : State} {post : State → Prop} {bit : Bool} {ctx : CheckContext}
  {flags : Script.Flags} {version : SigVersion} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The answer is on the stack. -/
private theorem checkFinish (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (bytes : row.bytes = encodeBool bit) (site : AnswerDone E (evalEntry + 7592) bit u)
    (named : op = 0xac ∨ op = 0xad) (opcode : readLE u.mem (E.sp + 204#64) 4 = word op)
    (next : Answering p H lib post S base start E mine k n 0xac 13 op bit (stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨hold, regs, pc⟩ := site
  simp only [Regs, answerLeft, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  obtain ⟨w, path, rest⟩ := checkEnd (altLo := E.altFirst) (altHi := E.altLast) linked
    (fixed.frame.room fixed.ses) hold named opcode (cell 336#64 8 _ (by simp [EvalCall.cells]))
    (cell 344#64 8 _ (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
  rw [← pc] at path
  refine .code path ?_
  unfold Answering at next
  by_cases fails : op ≠ 0xac ∧ u.regs 8 = 0
  · rw [ite_eq_left fails] at rest
    rw [ite_eq_right fails.1] at next
    obtain rfl : bit = false := by
      cases bit
      · rfl
      · exact absurd (r8.symm.trans fails.2) (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at next
    exact next.next (j := 0) fixed h hold rest (by decide)
  · rw [ite_eq_right fails] at rest
    obtain ⟨same, holdW, r20W, pcW⟩ := rest
    rw [r20] at r20W
    by_cases plain : op = 0xac
    · rw [ite_eq_left plain] at pcW next
      refine Checking.counted fixed (same.symm ▸ h) ⟨pcW, holdW⟩ r20W ?_
      rwa [stackItems_snoc, bytes]
    · rw [ite_eq_right plain] at pcW next
      cases bit
      · exact absurd ⟨plain, r8⟩ fails
      · simp only [↓reduceIte] at next
        exact verifyPop fixed (same.symm ▸ h) ⟨pcW, holdW⟩ r20W next

/-- Both operands are removed, and the answer is pushed. -/
theorem checkRemove (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (few : rows.length ≤ 4000000)
    (site : EvalSite E (evalEntry + 7360) u) (r20 : u.regs 20 = third)
    (answer : readLE u.mem (E.sp + 202#64) 1 = if bit then 1#64 else 0#64)
    (named : op = 0xac ∨ op = 0xad) (opcode : readLE u.mem (E.sp + 204#64) 4 = word op)
    (next : Answering p H lib post S base start E mine k n 0xac 13 op bit (stackItems rows)) :
    Served p lib post u := by
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec : Span p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside fixed.ses.gap
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  have free : rows.length < cap := by
    have := h.stack.fits
    simp only [List.length_append, List.length_singleton] at this
    omega
  have quiet : Quiet [] 204#64 4 := by decide
  have quiet1 : Quiet [] 202#64 1 := by decide
  have pushed (v : State) (hold : EvalHold E v.regs) (r20 : v.regs 20 = third)
      (pc : v.pc = evalEntry + 7442) (r25 : v.regs 25 = nextPlace out rows)
      (byte : readLE v.mem (E.sp + 202#64) 1 = if bit then 1#64 else 0#64)
      (code : readLE v.mem (E.sp + 204#64) 4 = word op)
      (stage : Stage H S base start E mine (k + 2) v.mem n old room last out cap rows []) :
      Served p lib post v := by
    obtain ⟨t, path, pcT, memT, regsT, r8⟩ := checkLoad (r := v.regs)
      (fixed.linked.work fixed.ses stage.work) (fixed.frame.room fixed.ses) hold
    rw [← pc] at path
    refine .code path ?_
    rw [byte] at r8
    rw [← memT] at stage code
    have holdT : EvalHold E t.regs := hold.keep fun j mem => regsT j (by
      rintro rfl
      simp [evalKept] at mem)
    obtain ⟨ptr, static⟩ := answers bit
    have source := stage.answerItem fixed static (answer_even bit)
    have size := answer_length bit
    refine (stage.spacious free).append (os := [(120#64, 8)]) (spill := [(120#64, 8, word _)]) fixed
      source (by rw [size]; cases bit <;> decide) (few.trans (by decide)) ?_
      (checkAppend size holdT (List.forall_mem_cons.mpr
        ⟨(regsT 25 (by decide)).trans r25, List.forall_mem_cons.mpr ⟨r8,
          List.forall_mem_singleton.mpr ((regsT 20 (by decide)).trans r20)⟩⟩) pcT readVec
        fixed.vecEven) fun w array more a done keep stageW => ?_
    · exact ⟨List.forall_mem_singleton.mpr ⟨by decide, by decide,
        (static.away.mono (fixed.frame.slot 120#64 8 (by decide)))⟩,
        List.forall_mem_singleton.mpr ⟨by dsimp only; decide, by dsimp only; decide⟩⟩
    · refine checkFinish fixed stageW rfl done named
        ((stage.slotKept fixed keep (by decide) (by decide)).trans code) next
  have removed (v : State) (hold : EvalHold E v.regs) (r20 : v.regs 20 = third)
      (pc : v.pc = evalEntry + 7402) (r13 : v.regs 13 = out)
      (r15 : v.regs 15 = nextPlace out rows + 24#64)
      (byte : readLE v.mem (E.sp + 202#64) 1 = if bit then 1#64 else 0#64)
      (code : readLE v.mem (E.sp + 204#64) 4 = word op)
      (stage : Stage H S base start E mine (k + 2) v.mem n old room last out cap
        (rows ++ [second]) []) : Served p lib post v := by
    have linked := fixed.linked.work fixed.ses stage.work
    obtain ⟨header, -, few, source, -, -⟩ := stage.top fixed
    refine stage.popped (os := []) (vals := [(20, third)]) (back := evalEntry + 7438)
      (Q := fun t => t.pc = evalEntry + 7442 ∧ t.regs 25 = nextPlace out rows) fixed (by decide)
      (by simp [saved]) (by simp) (by simp) (by simp) ?_ ?_ ?_
    · refine runThen (pc ▸ checkSecond linked hold (end_differs rfl few).1 r20 r13 r15 writeVec
        fixed.vecEven source (place_even stage.even rows) (stage.topVec fixed) header.first
        header.stop) ?_
      rintro t ⟨same, holdT, regsT, rest⟩
      refine ⟨t, .refl, ?_, ?_, holdT, regsT, rest⟩
      · rw [same]
        exact .store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _
      · rw [same]
        exact X86.StackReads.eight _ _ _
    · intro t done holdT regsT same stageT
      exact pushed t holdT (regsT _ (List.mem_singleton_self _)) done.1 done.2
        ((same.1 _ _ quiet1).trans byte) ((same.1 _ _ quiet).trans code) stageT
    · intro z pcZ holdZ regsZ same stageZ
      obtain ⟨t, path, pcT, memT, regsT, r25⟩ := checkRemoved (r := z.regs)
        (fixed.linked.work fixed.ses stageZ.work) holdZ readVec fixed.vecEven
      rw [← pcZ] at path
      exact .code path (pushed t (holdZ.keep fun j mem => regsT j (by
          rintro rfl
          simp [evalKept] at mem))
        ((regsT 20 (by decide)).trans (regsZ _ (List.mem_singleton_self _))) pcT
        (r25.trans stageZ.stack.last) (memT ▸ (same.1 _ _ quiet1).trans byte)
        (memT ▸ (same.1 _ _ quiet).trans code) (memT ▸ stageZ))
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨header, end_, few, source, -, -⟩ := h.top fixed
  refine h.popped (os := []) (vals := [(20, third)]) (back := evalEntry + 7398)
    (Q := fun t => t.pc = evalEntry + 7402 ∧ t.regs 15 = nextPlace out (rows ++ [second]) ∧
      t.regs 13 = out) fixed (by decide)
    (by simp [saved]) (by simp) (by simp) (by simp) ?_ ?_ ?_
  · refine runThen (site.pc ▸ checkFirst linked site.hold (end_differs rfl few).1 r20
      h.stack.first end_ readVec writeVec fixed.vecEven source (place_even h.even _)
      (h.topVec fixed) header.first header.stop) ?_
    rintro t ⟨same, holdT, regsT, rest⟩
    refine ⟨t, .refl, ?_, ?_, holdT, regsT, rest⟩
    · rw [same]
      exact .store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _
    · rw [same]
      exact X86.StackReads.eight _ _ _
  · intro t done holdT regsT same stageT
    exact removed t holdT (regsT _ (List.mem_singleton_self _)) done.1 done.2.2
      (done.2.1.trans up) ((same.1 _ _ quiet1).trans answer) ((same.1 _ _ quiet).trans opcode)
      stageT
  · intro z pcZ holdZ regsZ same stageZ
    obtain ⟨t, path, pcT, memT, regsT, r13, r15⟩ := checkBetween (r := z.regs)
      (fixed.linked.work fixed.ses stageZ.work) holdZ readVec fixed.vecEven
    rw [← pcZ] at path
    exact .code path (removed t (holdZ.keep fun j mem => regsT j (by
        rintro rfl
        simp [evalKept] at mem) (by
        rintro rfl
        simp [evalKept] at mem))
      ((regsT 20 (by decide) (by decide)).trans (regsZ _ (List.mem_singleton_self _))) pcT
      (r13.trans stageZ.stack.first) (r15.trans (stageZ.stack.last.trans up))
      (memT ▸ (same.1 _ _ quiet1).trans answer) (memT ▸ (same.1 _ _ quiet).trans opcode)
      (memT ▸ stageZ))

/-- The handler from its first instruction to the end of the opcode. -/
theorem checkOpcode (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start cell E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 23) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (few : rows.length ≤ 4000000)
    (site : EvalSite E (evalEntry + 2240) u) (named : op = 0xac ∨ op = 0xad)
    (opcode : readLE u.mem (E.sp + 204#64) 4 = word op)
    (good : ∀ bit, Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes =
      .ok bit → Answering p H lib post S base start E mine k n 0xac 13 op bit (stackItems rows))
    (bad : ∀ e, Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes =
      .error e → Failing p H lib post S base start E mine k 23) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have room' := fixed.frame.room fixed.ses
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  obtain ⟨-, end_, -, -, -, -⟩ := h.top fixed
  rw [up, BitVec.add_assoc] at end_
  obtain ⟨v, path, pcV, memV, holdV, r20, r6, r15⟩ := checkFound linked site.hold
    readVec fixed.vecEven (fixed.third.now h.work) fixed.third.read h.stack.first end_ rfl
    (by omega)
  rw [← site.pc] at path
  refine .code path ?_
  rw [← memV] at h opcode linked
  obtain ⟨w, path, keep, holdW, r20W, args⟩ := checkEnter (r := v.regs) linked room' holdV h.cells
    r20 r6 r15 rfl (by omega)
  rw [← pcV] at path
  refine .code path ?_
  obtain ⟨pcW, link, x10, x11, x12, x13, x15, x16, x17, errAt, outAt⟩ := args
  have stage := h.changes fixed keep (by decide) (by decide)
  have code : readLE w.mem (E.sp + 204#64) 4 = word op := by
    refine (keep.read (Clear.apart (r := (E.sp + 204#64, 4)) (List.forall_mem_map.mpr
      fun o mem => SlotsApart.spots (s := (204#64, 4)) ?_))).trans opcode
    exact (show ∀ o ∈ checkSlots, SlotsApart o (204#64, 4) by decide) o mem
  refine Stage.check (k := k + 2) sha secp faithful fixed spend within stage
    ⟨pcW, holdW.all.1, link, x10, x11, x12, x13, x15, x16, x17, errAt, outAt⟩
    fun z returned siteZ full codeZ failed answered stageZ => ?_
  have holdZ := holdW.back siteZ
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE z.mem (E.sp + o) i = w := stageZ.cells _ mem
  obtain ⟨t, path, rest⟩ := checkReturned (r := z.regs) (altLo := E.altFirst) (altHi := E.altLast)
    (fixed.linked.work fixed.ses stageZ.work) room' holdZ full
    (cell 336#64 8 _ (by simp [EvalCall.cells])) (cell 344#64 8 _ (by simp [EvalCall.cells]))
  rw [← siteZ.pc] at path
  refine .code path ?_
  cases answer : Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes with
  | ok bit =>
    obtain ⟨rfl, byte⟩ := answered bit answer
    simp only [↓reduceIte] at rest
    obtain ⟨pcT, holdT, r20T, same⟩ := rest
    exact checkRemove answers fixed (same.symm ▸ stageZ) few ⟨pcT, holdT⟩
      (r20T.trans ((siteZ.kept 20 (by simp [saved])).trans r20W)) (same.symm ▸ byte) named
      (same.symm ▸ codeZ.trans code) (good bit answer)
  | error e =>
    obtain ⟨rfl, status⟩ := failed e answer
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    have same : t.mem = z.mem := rest.2.2.2.2.2
    exact bad e answer t z.regs n old room last out cap _ holdZ (same.symm ▸ rest)
      (same.symm ▸ status) (same.symm ▸ stageZ.fewer (j := 2))

/-- Only a bad DER signature stops a signature check. -/
theorem check_error {code signature key : List UInt8} {e : Script.ScriptError}
    (failed : Spend.checkSigAnswerBy flags ctx version code signature key = .error e) :
    e = .sigDer := by
  unfold Spend.checkSigAnswerBy Script.Interpreter.checkSignatureEncoding at failed
  split at failed
  · cases failed
    rfl
  · cases failed

/-- Both opcodes, for a stack that passed the size check. -/
private theorem checkRuns {op : UInt8} {verify : Bool} (named : op.toNat = 0xac ∨ op.toNat = 0xad)
    (at2240 : target op = evalEntry + 2240) (form : (op.toNat = 0xac) = (verify = false))
    (run : ∀ (c : Script.Context) (s : Script.ExecState) (data : List UInt8) (next : Nat),
      Script.Interpreter.execute c data next (Script.Opcode.ofByte op) s =
        Script.Interpreter.checkSig c verify s) : EcdsaStackRuns 23 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post before around at_ _ done
  have h := at_.stage
  have few := at_.few
  have site : EvalSite E (evalEntry + 2240) u := at2240 ▸ at_.site
  rw [run] at done
  rcases two_rows rows with short | ⟨front, second, row, rfl⟩
  · unfold Script.Interpreter.checkSig at done
    rw [← at_.items] at done
    refine missingTwo (o := 2240) around.fixed h short (by decide) site ?_
    match rows, short with
    | [], _ => exact done
    | [_], _ => exact done
  · have stack := at_.items
    rw [stackItems_snoc, stackItems_snoc] at stack
    have ecdsa : c.sigVersion ≠ .tapscript := by
      intro eq
      rw [eq] at before
      cases before
    have code : Script.Interpreter.scriptCode c s = E.scriptCode := by
      rw [EvalCall.scriptCode, around.code, at_.separator]
      rfl
    simp only [List.length_append, List.length_singleton] at few
    unfold Script.Interpreter.checkSig at done
    rw [← stack] at done
    dsimp only at done
    rw [Spend.checkSignature_answerBy c s (around.checker before) ecdsa, code] at done
    refine checkOpcode around.services.sha around.services.secp around.services.faithful
      around.services.answers around.fixed (around.spend before) at_.within h (by omega) site named
      at_.opcode (fun bit answer => ?_) fun e answer => ?_
    · rw [answer] at done
      unfold Answering
      cases verify
      · rw [ite_eq_left (form.mpr rfl)]
        exact done
      · rw [ite_eq_right fun eq => absurd (form.mp eq) (by decide)]
        cases bit <;> exact done
    · obtain rfl := check_error answer
      rw [answer] at done
      exact done

/-- OP_CHECKSIG. -/
theorem checkSigRuns : EcdsaStackRuns 23 0xac :=
  checkRuns (verify := false) (.inl rfl) (by decide) (by simp) fun _ _ _ _ => rfl

/-- OP_CHECKSIGVERIFY. -/
theorem checkSigVerifyRuns : EcdsaStackRuns 23 0xad :=
  checkRuns (verify := true) (.inr rfl) (by decide) (by simp) fun _ _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.CoreEval
