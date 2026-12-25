import BtcLean.Impl.ISA.X86.InterpreterPopCall

/-!
  # The end of EQUALVERIFY on x86-64

  Checked claims:
  * `verifyPop`: a true answer is removed, and the opcode reaches the size
    check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop}

/-- The count of the elements reaches the size check. -/
private theorem verifyDone (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + 12725) u) (at_ : u.regs 3 = E.vec)
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have alt : readLE u.mem (E.sp + 320#64) 8 = E.altFirst :=
    h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd : readLE u.mem (E.sp + 328#64) 8 = E.altLast :=
    h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, same⟩ :=
    verifyCounted (f := f) (fs := fsV) linked room' top frame at_ readVec h.stack.first
      h.stack.last (le_trans h.stack.fits h.stack.small) alt altEnd
  exact .code path (next t old room last out cap rows ⟨pcT, topT, frameT.trans frame,
    scriptT.trans script, tlsT, path.direction.trans df⟩ r13 r15 r2 rfl (by rwa [same]))

/-- EQUALVERIFY removes a true answer. -/
theorem verifyPop (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 12710) u)
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, arg⟩ := verifyCall (f := f) (fs := fsV) linked room' top frame vecAt
  refine .code path (h.popCall fixed call arg (path.direction.trans df) (by decide)
    fun v site stage => ?_)
  have kept := site.kept
  rw [calleeSaved_all] at kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  exact verifyDone fixed stage ⟨site.pc, site.top, kept.2.1.trans frame, kept.2.2.1.trans script,
    site.tls, site.direction⟩ kept.1 next

end BtcLean.Impl.ISA.X86.Interpreter
