import BtcLean.Impl.ISA.Core.ExecHeld
import BtcLean.Impl.ISA.X86.InterpreterCheckCall
import BtcLean.Impl.ISA.X86.InterpreterExecData
import BtcLean.Impl.ISA.X86.TapCheckSigRequest
import BtcLean.Impl.ISA.X86.TapSigning

/-!
  # The call of EvalChecksig in a tapscript on x86-64

  CHECKSIG passes the same arguments in every version. In a tapscript the
  helper also reads and lowers the budget in the execution data, which R8
  names. This module shows that the state of EvalScript at the call meets the
  conditions of the helper. The operands may be any two elements of the
  stack, and the answer byte may be either of the two slots that CHECKSIG and
  CHECKSIGADD pass.

  Checked claims:
  * `tapRequest`: the operands, the budget and the checker of the call meet
    the conditions of `TapCheckSig.Request`.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (stackRange span_part)
open BtcLean.Impl.ISA.X86.CoreTaproot (Caller moves)
open BtcLean.Script (Context ExecState SpendContext)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The two places of the answer byte in the frame: CHECKSIG and
CHECKSIGVERIFY pass the first, CHECKSIGADD the second. -/
def OutSlot (o : Word) : Prop := o = 178#64 ∨ o = 179#64

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {g : Nat → Word} {o back : Word}
  {i j : Nat}
  {P : SchnorrPlaces} {ctx : SpendContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context} {s : ExecState}
  {encode : Point → Vector UInt8 64}

/-- The bytes of the execution data that the helper reads or writes. -/
theorem execPart (exec : EvalExec S E) (tap : E.version = 3#64) (o : Word) (i : Nat)
    (fit : o.toNat + i ≤ 121) : Part (E.exec + o, i) S ∧ Apart E.range (E.exec + o, i) := by
  have size : E.execSize = 121 := ite_eq_left tap
  have inside := exec.inside
  have apart := exec.apart
  rw [size] at inside apart
  have part : Part (E.exec + o, i) (E.exec, 121) := Part.at_ (s := (E.exec, 121)) o i fit
  exact ⟨part.trans inside, apart.mono_right part⟩

/-- A range apart from the shared stack is apart from the three places that
the helper writes. -/
theorem far_of {a : Word} {i : Nat} (away : Apart S (a, i))
    (stack : Part (stackRange (helperSp E)) S) (outIn : Part (E.sp + o, 1) S)
    (execIn : Part (E.exec + 80#64, 8) S) :
    TapCheckSig.Far (helperSp E) (E.sp + o) E.exec a i :=
  ⟨(away.mono stack).reads, (away.mono outIn).reads, (away.mono execIn).reads⟩

/-- The return link of the helper. -/
private theorem at184 : helperSp E + 184#64 = E.sp - 32#64 - 8 := by unfold helperSp; bv_omega

/-- The first stack argument. -/
private theorem at192 : helperSp E + 192#64 = E.sp - 32#64 := by unfold helperSp; bv_omega

/-- The second one. -/
private theorem at200 : helperSp E + 200#64 = E.sp - 24#64 := by unfold helperSp; bv_omega

/-- The third one. -/
private theorem at208 : helperSp E + 208#64 = E.sp - 16#64 := by unfold helperSp; bv_omega

/-- The fourth one. -/
private theorem at216 : helperSp E + 216#64 = E.sp - 8#64 := by unfold helperSp; bv_omega

/-- The link as a slot of the frame. -/
private theorem slot184 : helperSp E + 184#64 = E.sp + 18446744073709551576#64 := by
  unfold helperSp; bv_omega

/-- The first argument as a slot. -/
private theorem slot192 : helperSp E + 192#64 = E.sp + 18446744073709551584#64 := by
  unfold helperSp; bv_omega

/-- The second argument as a slot. -/
private theorem slot200 : helperSp E + 200#64 = E.sp + 18446744073709551592#64 := by
  unfold helperSp; bv_omega

/-- The arguments meet the conditions of EvalChecksig in tapscript. The
reference state `s` holds the budget. -/
theorem tapRequest (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (flagsArg : E.flags = Eval.Consensus.argument c.flags)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (hi : i < rows.length) (hj : j < rows.length) (si : rows[i] = second) (sj : rows[j] = row)
    (place : OutSlot o) (user : back.toNat < 2 ^ 47)
    (call : Calling (E.sp - 32#64) fs g heap coreAMD64EvalCheckSigBase back u)
    (df : u.directionFlag = false) (r7 : u.regs 7 = out + word (24 * i))
    (r6 : u.regs 6 = out + word (24 * j)) (r8 : u.regs 8 = E.exec)
    (r9 : u.regs 9 = (E.flags.truncate 32).zeroExtend 64)
    (checker : readLE u.mem (E.sp - 32#64) 8 = E.checker)
    (versionAt : readLE u.mem (E.sp - 24#64) 4 = (E.version.truncate 32).zeroExtend 64)
    (errAt : readLE u.mem (E.sp - 16#64) 8 = E.err)
    (outAt : readLE u.mem (E.sp - 8#64) 8 = E.sp + o) :
    TapCheckSig.Request p u (helperSp E) (out + word (24 * i)) second.ptr
      (out + word (24 * j)) row.ptr E.exec E.err (E.sp + o) E.checker P.table
      coreAMD64CheckSchnorrSignatureBase c.flags second.bytes row.bytes s.validationWeight := by
  have part : Part (stackRange (helperSp E)) S := helperPart.trans fixed.frame.inside
  have room' := fixed.frame.room fixed.ses (by decide)
  have low : helperSp E - BitVec.ofNat 64 65536 = E.sp + 18446744073709485856#64 :=
    congrArg Prod.fst (helperRange (E := E))
  have at184 := at184 (E := E)
  have at192 := at192 (E := E)
  have at200 := at200 (E := E)
  have at208 := at208 (E := E)
  have at216 := at216 (E := E)
  have slot184 := slot184 (E := E)
  have slot192 := slot192 (E := E)
  have slot200 := slot200 (E := E)
  have link := call.link
  rw [call.top] at link
  have outIn : Part (E.sp + o, 1) S :=
    fixed.frame.slot o 1 (by rcases place with rfl | rfl <;> decide)
  obtain ⟨budgetIn, budgetOut⟩ := execPart exec tap 80#64 8 (by decide)
  obtain ⟨initIn, initOut⟩ := execPart exec tap 74#64 1 (by decide)
  have far {a : Word} {i : Nat} (away : Apart S (a, i)) := far_of away part outIn budgetIn
  have stackFrame : Part (stackRange (helperSp E)) E.range := helperPart
  have linkFrame : Part (helperSp E + 184#64, 8) E.range := by
    rw [slot184]; exact E.slot _ 8 (by decide)
  have outFrame : Part (E.sp + o, 1) E.range :=
    E.slot o 1 (by rcases place with rfl | rfl <;> decide)
  have outLink : Apart (E.sp + o, 1) (helperSp E + 184#64, 8) := by
    rw [slot184]
    exact SlotsApart.spots (r := (o, 1)) (s := (18446744073709551576#64, 8))
      (by rcases place with rfl | rfl <;> decide)
  have outStack : Apart (E.sp + o, 1) (stackRange (helperSp E)) := by
    rw [helperRange]
    exact SlotsApart.spots (r := (o, 1)) (s := (18446744073709485856#64, 65720))
      (by rcases place with rfl | rfl <;> decide)
  have go := moves (p := p) (z := (0#64, S.2)) (sp := S.1) h.work (by simpa using Part.refl)
  have spend := objects.spend
  have this := objects.this
  have op1 := h.operand fixed hi part
  rw [si] at op1
  have keyOp {T : Word × Nat} (inT : Part T S) :
      CheckSig.Operand p H T u.mem (out + word (24 * j)) row.ptr row.bytes := by
    have op := h.operand fixed hj inT
    rwa [sj] at op
  have op2 := keyOp part
  have opOut := keyOp outIn
  have opExec := keyOp budgetIn
  have halves {T : Word × Nat} {a : Word} (away : Apart T (a, 16)) :
      Apart T (a, 8) ∧ Apart T (a + 8#64, 8) :=
    ⟨away.mono_right (Part.head (by decide)),
      away.mono_right (Part.at_ (s := (a, 16)) 8#64 8 (by decide : (8#64).toNat + 8 ≤ 16))⟩
  have reads {a : Word} (r : UserSpan p.readable a 16) :
      UserSpan p.readable a 8 ∧ UserSpan p.readable (a + 8#64) 8 :=
    ⟨by simpa using r.field 0 8 (by decide), r.field 8 8 (by decide)⟩
  have keyFar (sel : Word → Word) (eq : ∀ a, sel a = a ∨ sel a = a + 8#64) :
      TapCheckSig.Far (helperSp E) (E.sp + o) E.exec (sel (out + word (24 * j))) 8 := by
    rcases eq (out + word (24 * j)) with e | e <;> rw [e]
    · exact ⟨(halves op2.away).1.reads, (halves opOut.away).1.reads,
        (halves opExec.away).1.reads⟩
    · exact ⟨(halves op2.away).2.reads, (halves opOut.away).2.reads,
        (halves opExec.away).2.reads⟩
  have checkerRead : UserSpan p.readable P.this 8 :=
    ⟨by have := spend.checker.1.1; omega, fun i lt => (spend.checker.1.2 i (by omega)).1⟩
  have entryRead : UserSpan p.readable (P.table + 8#64) 8 :=
    ⟨spend.entry.1.1, fun i lt => (spend.entry.1.2 i lt).1⟩
  have checkerC : Caller p H S base E.checker 40 := this ▸ spend.checker
  have first : readLE base E.checker 8 = P.table := this ▸ spend.first
  have checkerRead : UserSpan p.readable E.checker 8 := this ▸ checkerRead
  exact {
    pc := call.pc
    top := call.top.trans at184.symm
    direction := df
    user := by rw [at184, link]; exact user
    linked := fixed.ses.code h.work
    room := by
      refine ⟨?_, ?_, ?_⟩
      · have := fixed.frame.aligned
        unfold helperSp
        rw [BitVec.toNat_sub]
        change (2 ^ 64 - 224 + E.sp.toNat) % 2 ^ 64 % 16 = 0
        omega
      · rw [low]
        exact room'.load _ _ (by decide)
      · rw [low]
        exact room'.store _ _ (by decide)
    args := by
      rw [slot192, slot200]
      exact ⟨room'.store _ _ (by decide), room'.store _ _ (by decide)⟩
    tls := by rw [call.tls]; exact fixed.ses.tls
    guardFar := by rw [call.tls]; exact far fixed.ses.away
    linkFar := ⟨outLink.reads, (budgetOut.mono linkFrame).symm.reads⟩
    sigArg := r7
    sigRead := reads op1.read
    sigAway := ⟨(halves op1.away).1.reads, (halves op1.away).2.reads⟩
    sigFirst := op1.first
    sigLast := op1.last
    sigSmall := h.short _ (si ▸ List.getElem_mem hi)
    keyArg := r6
    keyRead := reads op2.read
    keyFar := ⟨keyFar id (fun _ => .inl rfl), keyFar (· + 8#64) (fun _ => .inr rfl)⟩
    keyFirst := op2.first
    keyLast := op2.last
    keySmall := h.short _ (sj ▸ List.getElem_mem hj)
    execArg := r8
    initRead := span_part fixed.ses.read initIn (by decide : 1 < 2 ^ 47)
    initFar := ⟨(initOut.mono stackFrame).reads, (initOut.mono outFrame).reads⟩
    init := by
      rw [held.read 74#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
      exact objects.init
    budgetArea := ⟨span_part fixed.ses.read budgetIn (by decide : 8 < 2 ^ 47),
      span_part fixed.ses.write budgetIn (by decide : 8 < 2 ^ 47)⟩
    budgetFar := ⟨(budgetOut.mono stackFrame).reads, (budgetOut.mono outFrame).reads⟩
    budgetStack := (budgetOut.mono stackFrame).symm.reads
    budget := held.budget
    weightRange := weight
    flagsArg := by
      rw [r9, flagsArg, Eval.Consensus.argument]
      bv_decide
    versionArg := by rw [at200, versionAt, tap]; rfl
    checkerArg := at192 ▸ checker
    method := (go.read (checkerC.head 8 (by decide))).trans first
    methodRead := checkerRead
    methodFar := far ((Caller.apart checkerC).mono_right (Part.head (by decide)))
    entry := (go.read spend.entry).trans spend.method
    entryRead := entryRead
    entryFar := far (Caller.apart spend.entry)
    targetUser := by decide
    errArg := at208 ▸ errAt
    errSome := fixed.errSome
    errWrite := err_write fixed
    errAway := ⟨(fixed.errApart.mono stackFrame).symm.reads,
      (fixed.errApart.mono linkFrame).symm.reads,
      by rw [call.tls]; exact (fixed.ses.away.mono fixed.errInside).reads⟩
    outArg := at216 ▸ outAt
    outWrite := room'.store _ _ (by rcases place with rfl | rfl <;> decide)
    outStack := outStack.reads }

end BtcLean.Impl.ISA.X86.Interpreter
