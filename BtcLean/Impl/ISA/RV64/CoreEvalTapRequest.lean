import BtcLean.Impl.ISA.Core.ExecHeld
import BtcLean.Impl.ISA.RV64.CoreEvalCheckCall
import BtcLean.Impl.ISA.RV64.CoreEvalCheckCode
import BtcLean.Impl.ISA.RV64.CoreEvalExecData
import BtcLean.Impl.ISA.RV64.TapCheckSigRequest
import BtcLean.Impl.ISA.RV64.TapSigning

/-!
  # The call of EvalChecksig in a tapscript on RV64

  CHECKSIG passes the same arguments in every version. In a tapscript the
  helper also reads and lowers the budget in the execution data, which A4
  names. This module shows that the state of EvalScript at the call meets the
  conditions of the helper. The operands may be any two elements of the
  stack, and the answer byte may be either of the two slots that CHECKSIG and
  CHECKSIGADD pass.

  Checked claims:
  * `tapCheckEnter`: the code of CHECKSIG loads the execution data into A4
    as well as the arguments that `checkEnter` names.
  * `tapRequest`: the operands, the budget and the checker of the call meet
    the conditions of `TapCheckSig.Request`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.CoreTaproot (moves)
open CoreSpend
open BtcLean.Script (Context ExecState CheckContext)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The two places of the answer byte in the frame: CHECKSIG and
CHECKSIGVERIFY pass the first, CHECKSIGADD the second. -/
def OutSlot (o : Word) : Prop := o = 202#64 ∨ o = 203#64

/-- The call of EvalChecksig in a tapscript. The operands are the vectors at
`sig` and `key`, the answer byte is at offset `o` of the frame, and the call
returns to `back`. -/
def tapCall (E : EvalCall) (cell sig key : Word) (flags : Script.Flags) (o back : Word)
    (g : Nat → Word) : HelperCall where
  sp := helperSp E
  sig := sig
  key := key
  checker := E.checker
  err := E.err
  out := E.sp + o
  cell := cell
  back := back
  flags := flags
  version := .tapscript
  g := g

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out head third : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap count : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {r : Nat → Word} {o back : Word}
  {i j : Nat}
  {P : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context} {s : ExecState}
  {encode : Point → Vector UInt8 64}

/-- The arguments of EvalChecksig are loaded, with the execution data in A4. -/
theorem tapCheckEnter (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (cells : Cells m E.sp E.cells) (r20 : r 20 = third) (r6 : r 6 = out)
    (r15 : r 15 = word (24 * (count + 2)))
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000000) :
    CheckedArrives p ⟨evalEntry + 7310, r, m⟩ fun t =>
      Changes (spots E.sp checkSlots) m t.mem ∧ EvalHold E t.regs ∧ t.regs 20 = third ∧
      t.pc = helperEntry ∧ t.regs 1 = evalEntry + 7352 ∧ t.regs 10 = head ∧
      t.regs 11 = head + 24#64 ∧ t.regs 12 = E.codeStart ∧ t.regs 13 = E.stop ∧
      t.regs 14 = E.exec ∧ t.regs 15 = E.flags ∧ t.regs 16 = E.checker ∧
      t.regs 17 = E.version ∧ readLE t.mem E.sp 8 = E.err ∧
      readLE t.mem (E.sp + 8#64) 8 = E.sp + 202#64 := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  obtain ⟨total, back, -⟩ := two_operands at_ small
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c48 := cell 48#64 8 E.codeStart (by simp [EvalCall.cells])
  have c56 := cell 56#64 8 E.flags (by simp [EvalCall.cells])
  have c88 := cell 88#64 8 E.checker (by simp [EvalCall.cells])
  have c80 := cell 80#64 8 E.exec (by simp [EvalCall.cells])
  refine enterPiece .check 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r9, r19, r21, r27, r6, r15, c48, c56, c88, c80]
  have h24 : word (24 * (count + 2)) + (18446744073709551592#64 + out) = head + 24#64 := by
    bv_omega
  have h48 : word (24 * (count + 2)) + (18446744073709551568#64 + out) = head := by bv_omega
  refine ⟨_, .refl, ?_, hold.keep (by simp [evalKept, put_apply]), r20, by dsimp only; decide, rfl,
    h48, h24, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  rotate_left
  · exact (X86.StackReads.topSkips _ (by decide)).trans (X86.StackReads.eight _ _ _)
  · refine (X86.StackReads.skip _ _ (by decide)).trans ?_
    exact (X86.StackReads.skipTop _ (by decide)).trans (X86.StackReads.eight _ _ _)
  exact ((Changes.store (off := 8) List.mem_cons_self (by decide)
    (by rw [BitVec.add_zero]) _ _).trans (.store (off := 0) List.mem_cons_self (by decide)
      (by rw [BitVec.add_zero, BitVec.add_zero]) _ _)).trans (.store (off := 0)
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)

/-- The bytes of the execution data that the helper reads or writes. -/
theorem execPart (exec : EvalExec S E) (tap : E.version = 3#64) (o : Word) (i : Nat)
    (fit : o.toNat + i ≤ 121) : Part (E.exec + o, i) S ∧ Apart E.range (E.exec + o, i) := by
  have size : E.execSize = 121 := ite_eq_left tap
  have inside := exec.inside
  have apart := exec.apart
  rw [size] at inside apart
  have part : Part (E.exec + o, i) (E.exec, 121) := Part.at_ (s := (E.exec, 121)) o i fit
  exact ⟨part.trans inside, apart.mono_right part⟩

/-- The answer byte lies in the frame. -/
theorem outFrame (place : OutSlot o) : Part (E.sp + o, 1) E.range :=
  E.slot o 1 (by rcases place with rfl | rfl <;> decide)

/-- It is apart from the stack of the helper. -/
theorem outHelper (place : OutSlot o) : Apart (E.sp + o, 1) (helperRange (helperSp E)) := by
  rw [helperRange_eq]
  exact SlotsApart.spots (r := (o, 1)) (s := (18446744073709485840#64, 65776))
    (by rcases place with rfl | rfl <;> decide)

/-- The stack frame of the helper. -/
theorem helperFrame (fixed : EvalFixed p H lib S base start cell E) :
    StackFrame S 65536 240 (helperSp E) := by
  refine ⟨?_, helperPart.trans fixed.frame.inside⟩
  have := fixed.frame.aligned
  change (E.sp - 240#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 240 + E.sp.toNat) % 2 ^ 64 % 16 = 0
  omega

/-- The arguments meet the conditions of EvalChecksig in tapscript. The
reference state `s` holds the budget. -/
theorem tapRequest (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (flagsArg : E.flags = X86.Eval.Consensus.argument c.flags)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (hi : i < rows.length) (hj : j < rows.length) (si : rows[i] = second) (sj : rows[j] = row)
    (place : OutSlot o) (even : back.toNat % 2 = 0)
    (pc : u.pc = helperEntry) (top : u.regs 2 = E.sp) (link : u.regs 1 = back)
    (r10 : u.regs 10 = out + word (24 * i)) (r11 : u.regs 11 = out + word (24 * j))
    (r14 : u.regs 14 = E.exec) (r15 : u.regs 15 = E.flags) (r16 : u.regs 16 = E.checker)
    (r17 : u.regs 17 = E.version) (errAt : readLE u.mem E.sp 8 = E.err)
    (outAt : readLE u.mem (E.sp + 8#64) 8 = E.sp + o) :
    TapCheckSig.Request p u
      (tapCall E cell (out + word (24 * i)) (out + word (24 * j)) c.flags o back u.regs)
      E.exec second.ptr row.ptr P.table coreRV64CheckSchnorrSignatureBase (readLE base cell 8)
      second.bytes row.bytes s.validationWeight := by
  have frame := helperFrame fixed
  have part : Part (helperRange (helperSp E)) S := frame.inside
  have room' := fixed.frame.room fixed.ses
  have at240 : helperSp E + 240#64 = E.sp := BitVec.sub_add_cancel _ _
  have at248 : helperSp E + 248#64 = E.sp + 8#64 := by unfold helperSp; bv_omega
  have outIn : Part (E.sp + o, 1) S := (outFrame place).trans fixed.frame.inside
  obtain ⟨budgetIn, budgetOut⟩ := execPart exec tap 80#64 8 (by decide)
  obtain ⟨initIn, initOut⟩ := execPart exec tap 74#64 1 (by decide)
  have far {a : Word} {i : Nat} (away : Apart S (a, i)) :
      TapCheckSig.Far (tapCall E cell (out + word (24 * i)) (out + word (24 * j)) c.flags o back
        u.regs) E.exec a i :=
    ⟨(away.mono part).reads, (away.mono outIn).reads, (away.mono budgetIn).reads⟩
  have stackFrame : Part (helperRange (helperSp E)) E.range := helperPart
  have spend := objects.spend
  have op1 := h.operand fixed hi part
  rw [si] at op1
  have keyOp {T : Word × Nat} (inT : Part T S) :
      Operand p H T u.mem (out + word (24 * j)) row.ptr row.bytes := by
    have op := h.operand fixed hj inT
    rwa [sj] at op
  have op2 := keyOp part
  have opOut := keyOp outIn
  have opExec := keyOp budgetIn
  have halves {T : Word × Nat} {a : Word} (away : Apart T (a, 16)) :
      Apart T (a, 8) ∧ Apart T (a + 8#64, 8) :=
    ⟨away.mono_right (Part.head (by decide)),
      away.mono_right (Part.at_ (s := (a, 16)) 8#64 8 (by decide : (8#64).toNat + 8 ≤ 16))⟩
  have reads {a : Word} (r : Span p.readable a 16) (even : a.toNat % 8 = 0) :
      DataAccess p.readable a 8 ∧ DataAccess p.readable (a + 8#64) 8 :=
    ⟨first_access r even 8 (by decide) (by decide),
      field_access r even 8#64 8 (by decide) (by decide)⟩
  have keyFar (sel : Word → Word) (eq : ∀ a, sel a = a ∨ sel a = a + 8#64) :
      TapCheckSig.Far (tapCall E cell (out + word (24 * i)) (out + word (24 * j)) c.flags o back
        u.regs) E.exec (sel (out + word (24 * j))) 8 := by
    rcases eq (out + word (24 * j)) with e | e <;> rw [e]
    · exact ⟨(halves op2.away).1.reads, (halves opOut.away).1.reads,
        (halves opExec.away).1.reads⟩
    · exact ⟨(halves op2.away).2.reads, (halves opOut.away).2.reads,
        (halves opExec.away).2.reads⟩
  have checkerOwn : H.Owned base P.this 8 := fun i lt => (spend.checker.1.2 i (by omega)).2
  have checkerAway : Apart S (P.this, 8) :=
    (CoreTaproot.HeldRange.apart spend.checker).mono_right (Part.head (by decide))
  have entryOwn : H.Owned base (P.table + 8#64) 8 := fun i lt => (spend.entry.1.2 i lt).2
  have entryAway : Apart S (P.table + 8#64, 8) := CoreTaproot.HeldRange.apart spend.entry
  have thisP := objects.this
  have checkerRead : Span p.readable P.this 8 :=
    ⟨by have := spend.checker.1.1; omega, fun i lt => (spend.checker.1.2 i (by omega)).1⟩
  have entryRead : Span p.readable (P.table + 8#64) 8 :=
    ⟨spend.entry.1.1, fun i lt => (spend.entry.1.2 i lt).1⟩
  rw [thisP] at checkerOwn checkerAway checkerRead
  have first : readLE base E.checker 8 = P.table := thisP ▸ spend.first
  have errFar : Apart (helperRange (helperSp E)) (E.err, 4) := fixed.errApart.mono stackFrame
  exact {
    pc := pc
    top := top.trans at240.symm
    kept := fun _ _ => rfl
    link := link
    even := even
    linked := fixed.ses.code h.work
    room := frame.room fixed.ses
    seen := frame.seen fixed.ses h.work
    guardFar := ⟨(fixed.ses.away.mono outIn).reads, (fixed.ses.away.mono budgetIn).reads,
      (fixed.ses.away.mono fixed.errInside).reads⟩
    sigArg := r10
    sigRead := reads op1.read op1.even
    sigAway := ⟨(halves op1.away).1.reads, (halves op1.away).2.reads⟩
    sigFirst := op1.first
    sigLast := op1.last
    sigSmall := h.short _ (si ▸ List.getElem_mem hi)
    keyArg := r11
    keyRead := reads op2.read op2.even
    keyFar := ⟨keyFar id (fun _ => .inl rfl), keyFar (· + 8#64) (fun _ => .inr rfl)⟩
    keyFirst := op2.first
    keyLast := op2.last
    keySmall := h.short _ (sj ▸ List.getElem_mem hj)
    execArg := r14
    initRead := ⟨Nat.mod_one _, span_part fixed.ses.read initIn ⟨_, fixed.ses.last⟩⟩
    initFar := ⟨(initOut.mono stackFrame).reads, (initOut.mono (outFrame place)).reads⟩
    init := by
      rw [held.read 74#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
      exact objects.init
    budgetArea := by
      have even80 : (E.exec + 80#64).toNat % 8 = 0 := by
        have := objects.even
        rw [BitVec.toNat_add]
        change (E.exec.toNat + 80) % 2 ^ 64 % 8 = 0
        omega
      exact ⟨⟨even80, span_part fixed.ses.read budgetIn ⟨_, fixed.ses.last⟩⟩,
        ⟨even80, span_part fixed.ses.write budgetIn fixed.ses.gap⟩⟩
    budgetFar := ⟨(budgetOut.mono stackFrame).reads, (budgetOut.mono (outFrame place)).reads⟩
    budgetStack := (budgetOut.mono stackFrame).symm.reads
    budget := held.budget
    weightRange := weight
    flagsArg := r15.trans flagsArg
    versionArg := r17.trans tap
    checkerArg := r16
    method := (h.work.read checkerOwn checkerAway.reads).trans first
    methodRead := ⟨by change E.checker.toNat % 8 = 0; rw [← thisP]; exact spend.checkerEven,
      checkerRead⟩
    methodFar := far checkerAway
    entry := (h.work.read entryOwn entryAway.reads).trans spend.method
    entryRead := ⟨spend.entryEven, entryRead⟩
    entryFar := far entryAway
    targetEven := by decide
    errArg := by
      change readLE u.mem (helperSp E + 240#64) 8 = _
      rw [at240]
      exact errAt
    errRead := by
      change DataAccess p.readable (helperSp E + 240#64) 8
      rw [at240]
      simpa using room'.load 0#64 8 (by decide) (by decide)
    errSome := fixed.errSome
    errWrite := err_write fixed
    errStack := errFar.symm.reads
    outArg := by
      change readLE u.mem (helperSp E + 248#64) 8 = _
      rw [at248]
      exact outAt
    outRead := by
      change DataAccess p.readable (helperSp E + 248#64) 8
      rw [at248]
      exact room'.load 8#64 8 (by decide) (by decide)
    outWrite := room'.store o 1 (by rcases place with rfl | rfl <;> decide) (by
      rcases place with rfl | rfl <;> decide)
    outStack := (outHelper place).reads }

end BtcLean.Impl.ISA.RV64.CoreEval
