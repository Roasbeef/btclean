import BtcLean.Impl.ISA.X86.InterpreterCheckCall
import BtcLean.Impl.ISA.X86.InterpreterCheckPush

/-!
  # CHECKSIG on x86-64

  Checked claims:
  * `checkOperands`: CHECKSIG and CHECKSIGVERIFY replace the signature and
    the key by the reference answer. If the reference rejects the encoding,
    the script fails with the same status. They use at most 22 requests.
  * `checkAfter`: behind the return of the helper the answer is pushed, or
    the script fails with the status that the helper stored.
  * `checkOpcode`: CHECKSIG has no further step.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Script.Interpreter (encodeBool)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {post : State → Prop}
  {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion} {bit : Bool}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {op : Word}

/-- What follows CHECKSIG for each reference answer. -/
def Answering (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (rest : List (List UInt8)) :
    Except Script.ScriptError Bool → Prop
  | .ok bit => Going p H lib post S base start fs E mine k n (encodeBool bit :: rest)
  | .error _ => Failing p H lib post S base start fs E mine k 23

/-- The answer is on the stack and in R14, and the code looks at the opcode
again. -/
def Answered (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (op : Word) (rest : List (List UInt8)) :
    Except Script.ScriptError Bool → Prop
  | .ok bit => ∀ v old room last out cap rows ptr, EvalSite fs E (evalEntry + 13999) v →
      v.regs 14 = (if bit then 1#64 else 0#64) → readLE v.mem (E.sp + 180#64) 4 = op →
      stackItems rows = rest →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨ptr, answerSize bit, encodeBool bit⟩]) [] → Served p lib post v
  | .error _ => Failing p H lib post S base start fs E mine k 23

/-- Both operands are removed, and the answer is pushed. -/
private theorem checkRemove (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 13719) u)
    (answer : readLE u.mem (E.sp + 178#64) 1 = if bit then 1#64 else 0#64)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = op)
    (next : Answered p H lib post S base start fs E mine k n op (stackItems rows) (.ok bit)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have some : rows.length < cap := by
    have := h.stack.fits
    simp at this
    omega
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
  have pushed (v : State) (site : EvalSite fs E (evalEntry + 13834) v)
      (at_ : v.regs 3 = nextPlace out rows)
      (byte : readLE v.mem (E.sp + 178#64) 1 = if bit then 1#64 else 0#64)
      (code : readLE v.mem (E.sp + 180#64) 4 = op)
      (stage : Stage H S base start E mine (k + 1) v.mem n old room last out cap rows []) :
      Served p lib post v :=
    checkAnswered (bit := bit) answers fixed stage some site at_ byte code
      fun z ptr siteZ answerZ codeZ stageZ =>
        next z old room last out cap rows ptr siteZ answerZ codeZ rfl stageZ
  have removed (v : State) (site : EvalSite fs E (evalEntry + 13785) v)
      (at_ : v.regs 0 = nextPlace out rows + 24#64) (from_ : v.regs 1 = out)
      (byte : readLE v.mem (E.sp + 178#64) 1 = if bit then 1#64 else 0#64)
      (code : readLE v.mem (E.sp + 180#64) 4 = op)
      (stage : Stage H S base start E mine (k + 1) v.mem n old room last out cap
        (rows ++ [second]) []) : Served p lib post v := by
    have linked := fixed.linked.work fixed.ses stage.work
    have vecAt : readLE v.mem (E.sp + 160#64) 8 = E.vec :=
      stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
    obtain ⟨header, -, few, source, -, -⟩ := stage.top fixed
    refine stage.popped (os := []) (g := put (put v.regs 14 E.vec) 3 (nextPlace out rows))
      (back := evalEntry + 13830) (Q := fun t => t.pc = evalEntry + 13834 ∧ t.fsBase = fs ∧
        t.regs 4 = E.sp ∧ t.regs 5 = v.regs 5 ∧ t.regs 12 = v.regs 12 ∧
        t.regs 3 = nextPlace out rows) fixed site.direction (by decide) (by simp) (by simp)
      ?_ ?_ ?_
    · obtain ⟨pc, r, f, m, fsV⟩ := v
      obtain ⟨pcE, top, frame, script, tls, df⟩ := site
      dsimp only at *
      subst pcE tls
      exact checkSecond linked room' top frame vecAt writeVec at_ from_ rfl few source
        (stage.topVec fixed) header.first header.stop
    · intro t dfT done keptT stageT
      obtain ⟨pcT, tlsT, topT, frameT, scriptT, r3⟩ := done
      exact pushed t ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script, tlsT, dfT⟩ r3
        ((keptT 178#64 1 (by decide)).trans byte) ((keptT 180#64 4 (by decide)).trans code) stageT
    · intro z siteZ keptM stageZ
      have linkedZ := fixed.linked.work fixed.ses stageZ.work
      have lastZ := stageZ.stack.last
      have keptZ := siteZ.kept
      rw [calleeSaved_all] at keptZ
      simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptZ
      obtain ⟨pc, r, f, m, fsV⟩ := z
      obtain ⟨pcE, top, -, tls, df⟩ := siteZ
      dsimp only at *
      subst pcE tls
      obtain ⟨-, t, path, pcT, tlsT, regs, r3, same⟩ := checkRemoved (f := f) (fs := fsV) linkedZ
        keptZ.2.2.2.2.1 readVec lastZ
      exact .code path (pushed t ⟨pcT, (regs 4 (by decide)).trans top,
        (regs 5 (by decide)).trans (keptZ.2.1.trans site.frame),
        (regs 12 (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
        path.direction.trans df⟩ r3 (same.symm ▸ (keptM 178#64 1 (by decide)).trans byte)
        (same.symm ▸ (keptM 180#64 4 (by decide)).trans code) (same.symm ▸ stageZ))
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨header, end_, few, source, -, -⟩ := h.top fixed
  refine h.popped (os := []) (g := put u.regs 3 E.vec) (back := evalEntry + 13778)
    (Q := fun t => t.pc = evalEntry + 13785 ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      t.regs 5 = u.regs 5 ∧ t.regs 12 = u.regs 12 ∧
      t.regs 0 = nextPlace out (rows ++ [second]) ∧ t.regs 1 = out) fixed site.direction
    (by decide) (by simp) (by simp) ?_ ?_ ?_
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    exact checkFirst linked room' top frame vecAt readVec writeVec h.stack.first end_ rfl few
      source (h.topVec fixed) header.first header.stop
  · intro t dfT done keptT stageT
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r0, r1⟩ := done
    exact removed t ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script, tlsT, dfT⟩
      (r0.trans up) r1 ((keptT 178#64 1 (by decide)).trans answer)
      ((keptT 180#64 4 (by decide)).trans opcode) stageT
  · intro z siteZ keptM stageZ
    have linkedZ := fixed.linked.work fixed.ses stageZ.work
    have firstZ := stageZ.stack.first
    have lastZ := stageZ.stack.last
    have keptZ := siteZ.kept
    rw [calleeSaved_all] at keptZ
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptZ
    obtain ⟨pc, r, f, m, fsV⟩ := z
    obtain ⟨pcE, top, -, tls, df⟩ := siteZ
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, regs, r0, r1, same⟩ := checkBetween (f := f) (fs := fsV)
      linkedZ keptZ.1 readVec firstZ lastZ
    exact .code path (removed t ⟨pcT, (regs 4 (by decide) (by decide)).trans top,
      (regs 5 (by decide) (by decide)).trans (keptZ.2.1.trans site.frame),
      (regs 12 (by decide) (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
      path.direction.trans df⟩ (r0.trans up) r1
      (same.symm ▸ (keptM 178#64 1 (by decide)).trans answer)
      (same.symm ▸ (keptM 180#64 4 (by decide)).trans opcode) (same.symm ▸ stageZ))

/-- Behind the return from EvalChecksig the code pushes the answer, or it
leaves with the status that the callee stored. -/
theorem checkAfter {returned : Bool} {c : Nat} {v : State} {g : Nat → Word}
    (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) v.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : CallSite (E.sp - 32#64) fs g (evalEntry + 13704) v)
    (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (answer : (v.regs 0).truncate 8 = if returned then 1#8 else 0#8)
    (opcode : readLE v.mem (E.sp + 180#64) 4 = op)
    (good : returned = true → ∃ bit, readLE v.mem (E.sp + 178#64) 1 =
      (if bit then 1#64 else 0#64) ∧
      Answered p H lib post S base start fs E mine k n op (stackItems rows) (.ok bit))
    (bad : returned = false → readLE v.mem E.err 4 = word c ∧
      Failing p H lib post S base start fs E mine k c) :
    Served p lib post v := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have alt : readLE v.mem (E.sp + 320#64) 8 = E.altFirst :=
    h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd : readLE v.mem (E.sp + 328#64) 8 = E.altLast :=
    h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
  obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := site
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  obtain ⟨-, z, pathZ, rest⟩ := checkReturned (f := fV) (fs := fsV) linked room' topV
    (keptV.2.1.trans frame) answer alt altEnd
  have dfZ := pathZ.direction.trans dfV
  refine .code pathZ ?_
  cases returned
  · obtain ⟨status, next⟩ := bad rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨pcZ, tlsZ, topZ, frameZ, scriptZ, r13, r15, r14, same⟩ := rest
    exact next z n old room last out cap _ ⟨pcZ, topZ, frameZ,
      scriptZ.trans (keptV.2.2.1.trans script), tlsZ, dfZ⟩ r13 r15 r14 (same.symm ▸ status)
      (same.symm ▸ h.fewer (j := 1))
  · obtain ⟨bit, byte, next⟩ := good rfl
    simp only [↓reduceIte] at rest
    obtain ⟨pcZ, tlsZ, topZ, frameZ, scriptZ, same⟩ := rest
    exact checkRemove answers fixed (same.symm ▸ h) ⟨pcZ, topZ,
      frameZ.trans (keptV.2.1.trans frame), scriptZ.trans (keptV.2.2.1.trans script), tlsZ, dfZ⟩
      (same.symm ▸ byte) (same.symm ▸ opcode) next

/-- The handler of CHECKSIG and CHECKSIGVERIFY from its first instruction to
the answer. -/
theorem checkOperands (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 3420) u)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = op)
    (next : Answered p H lib post S base start fs E mine k n op (stackItems rows)
      (Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
  obtain ⟨-, end_, few, -, -, -⟩ := h.top fixed
  rw [up, BitVec.add_assoc] at end_
  rw [List.length_append, List.length_singleton] at few
  have dataAt := cell 88#64 8 E.codeStart (by simp [EvalCall.cells])
  have stopAt := cell 144#64 8 E.stop (by simp [EvalCall.cells])
  have flagsAt := cell 104#64 4 E.flags (by simp [EvalCall.cells])
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells])
  have versionAt := cell 168#64 4 E.version (by simp [EvalCall.cells])
  have checkerAt := cell 72#64 8 E.checker (by simp [EvalCall.cells])
  have execAt := cell 80#64 8 E.exec (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, call, r7, r6, r2, r1, r9, a1, a2, a3, a4, -⟩ :=
    checkEnter (f := f) (fs := fsV) linked room' top frame vecAt readVec h.stack.first end_ rfl
      (by omega) dataAt stopAt flagsAt errAt versionAt checkerAt execAt
  have staged := h.changes fixed keep (by decide) (by decide)
  have link : Changes (spots E.sp [(18446744073709551576#64, 8)]) heap w.mem := by
    rw [call.mem, show E.sp - 32#64 - 8 = E.sp + 18446744073709551576#64 by bv_omega]
    exact storeLE_changes
  have stage := staged.changes fixed link (by decide) (by decide)
  have code : readLE w.mem (E.sp + 180#64) 4 = op := by
    refine (link.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_singleton.mpr
      (SlotsApart.spots (r := (18446744073709551576#64, 8)) (s := (180#64, 4))
        (by decide))))).trans ?_
    refine (keep.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_map.mpr
      fun o mem => SlotsApart.spots (s := (180#64, 4)) ?_))).trans opcode
    exact (show ∀ o ∈ checkSlots, SlotsApart o (180#64, 4) by decide) o mem
  refine .code path (Stage.check (k := k + 1) sha secp faithful fixed spend within stage
    call (path.direction.trans df) r7 r6 r2 r1 r9 a1 a2 a3 a4
    fun v returned siteV bit _ codeV bad good stageV => ?_)
  have after := checkAfter (post := post) (n := n) (c := 23) answers fixed stageV siteV frame
    script bit (codeV.trans code)
  unfold Answered at next
  split at next
  · rename_i ok eq
    exact after (fun _ => ⟨ok, (good ok eq).2, next⟩) fun no => absurd (good ok eq).1 (by simp [no])
  · rename_i e eq
    exact after (fun yes => absurd (bad e eq).1 (by simp [yes])) fun _ => ⟨(bad e eq).2, next⟩

/-- The CHECKSIG handler from its first instruction to the end of the opcode. -/
theorem checkOpcode (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 3420) u)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0xac)
    (next : Answering p H lib post S base start fs E mine k n (stackItems rows)
      (Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes)) :
    Served p lib post u := by
  refine checkOperands sha secp faithful answers fixed spend within h site opcode ?_
  cases answer : Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes with
  | error e =>
    rw [answer] at next
    exact next
  | ok bit =>
    rw [answer] at next
    intro v old room last out cap rows ptr site _ code items stage
    have linked := fixed.linked.work fixed.ses stage.work
    have room' := fixed.frame.room fixed.ses (by decide)
    obtain ⟨-, t, path, pcT, tlsT, regs, same⟩ :=
      site.arrives (checkEnd linked room' site.frame code)
    exact .code path (next t old room last out cap _ ⟨pcT, regs ▸ site.top, regs ▸ site.frame,
      regs ▸ site.script, tlsT, path.direction.trans site.direction⟩
      (by rw [stackItems_snoc, items]) (same.symm ▸ stage))

end BtcLean.Impl.ISA.X86.Interpreter
