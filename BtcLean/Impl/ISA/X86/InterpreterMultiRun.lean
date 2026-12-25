import BtcLean.Impl.ISA.Spend.MultisigCounts
import BtcLean.Impl.ISA.X86.InterpreterMultiBody
import BtcLean.Impl.ISA.X86.InterpreterMultiKeys
import BtcLean.Impl.ISA.X86.InterpreterMultiSigsCode
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode
import BtcLean.Impl.ISA.X86.InterpreterTop
import BtcLean.Impl.ISA.X86.InterpreterMultiTap

/-!
  # OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY on x86-64

  Checked claims:
  * `multisigRuns`: the handler has the result of the reference for every
    stack, including the order of all errors. The two forms differ only at
    the end.
  * The premise about a number of more than four bytes comes from the
    contract of the loop. Core throws an exception there.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Spend (afterKeys afterSigs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode SpendContext)
open BtcLean.Script.Interpreter (encodeBool)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n keys sigs room outCap : Nat} {last : List UInt8}
  {rows : List StackRow} {q : Nat → Word} {u t : State} {post : State → Prop} {v : Int}
  {ctx : SpendContext} {c : Context} {s : ExecState} {verify : Bool}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The rule of the reference after the counts is the one of the handler. -/
theorem finish_of (items : stackItems rows = s.stack) (code : E.scriptCode =
      Script.Interpreter.scriptCode c s) (enough : keys + 3 + sigs ≤ rows.length)
    (done : StackHandled p H lib post S base start fs E mine k (afterSigs c verify s keys sigs))
    (fixed : EvalFixed p H lib S base start fs E) :
    Finish p H lib post S base start fs E mine k (s.opCount + keys) c verify
      (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes
      ((stackItems rows).drop (keys + sigs + 3)) (matched E c rows keys sigs) := by
  have some : s.stack[keys + sigs + 2]? =
      .some (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes := by
    rw [← items, List.getElem?_eq_getElem (by rw [stackItems_length]; omega), stackItems_get]
    congr 3
    omega
  have same : signedCode E c.sigVersion rows keys sigs = if c.sigVersion = .base then
      ((s.stack.drop (keys + 2)).take sigs).foldl (fun code sig =>
        Script.findAndDelete code (Script.pushEncoding sig)) (Script.Interpreter.scriptCode c s)
      else Script.Interpreter.scriptCode c s := by
    unfold signedCode signatures
    rw [items, code]
    by_cases eq : c.sigVersion = .base
    · rw [ite_eq_left eq]
      congr 1
      funext code sig
      exact ite_eq_left eq
    · rw [ite_eq_right eq]
      generalize (s.stack.drop (keys + 2)).take sigs = left
      generalize Script.Interpreter.scriptCode c s = code
      induction left with
      | nil => rfl
      | cons sig left ih => rw [List.foldl_cons, stripped, ite_eq_right eq, ih]
  unfold afterSigs at done
  rw [some] at done
  dsimp only at done
  rw [← same, ← items] at done
  change StackHandled p H lib post S base start fs E mine k ((matched E c rows keys sigs).bind _)
    at done
  cases answer : matched E c rows keys sigs with
  | error e =>
    rw [answer] at done
    exact done
  | ok ok =>
    rw [answer] at done
    dsimp only [Except.bind] at done
    unfold Finish Ending
    dsimp only
    generalize (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes = dummy at done ⊢
    generalize c.flags.nullDummy = strict at done ⊢
    cases strict <;> cases verify <;> cases ok <;> cases dummy <;>
      simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte, ne_eq, not_true_eq_false,
        reduceCtorEq, not_false_eq_true] <;>
      first
      | exact done
      | exact Checking.going fixed done

/-- The number of signatures is tested, and the rest of the handler runs. -/
private theorem sigsTest (around : EvalAround p H lib S base start fs E table tx cache ctx c encode
      pair) (before : c.sigVersion.isPreTapscript = true)
    (h : Stage H S base start E mine (k + 402) u.mem (s.opCount + keys) old room last out outCap
      rows [])
    (items : stackItems rows = s.stack) (code : E.scriptCode =
      Script.Interpreter.scriptCode c s) (within : E.separator ≤ E.code.length)
    (site : CallSite E.sp fs q (evalEntry + 15871) u) (frame : q 5 = E.sp + 1840#64)
    (script : q 12 = E.script) (one : q 13 = 1) (count : q 15 = word keys) (few : keys ≤ 20)
    (value : readLE u.mem (E.sp + 280#64) 8 = BitVec.ofInt 64 v) (bound : v.natAbs < 2 ^ 31)
    (dropAt : readLE u.mem (E.sp + 28#64) 4 = word (keys + 2))
    (keysAt : readLE u.mem (E.sp + 44#64) 4 = word keys)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = codeOf verify)
    (next : StackHandled p H lib post S base start fs E mine k
      (if v < 0 ∨ (keys : Int) < v then .error .sigCount else afterSigs c verify s keys v.toNat)) :
    Served p lib post u := by
  have fixed := around.fixed
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have small := le_trans h.stack.fits h.stack.small
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have out_ := h.countExits fixed
  have first := h.stack.first
  have last_ := h.stack.last
  have kept := calleeSaved_all.mp site.kept
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, whole, rfl, df⟩ := site
  dsimp only at *
  by_cases range : v < 0 ∨ (keys : Int) < v
  · rw [ite_eq_left range] at next
    obtain ⟨-, t, path, heap, keep, state⟩ := sigsBad (f := f) (fs := fs0) linked room' top
      (kept.2.1.trans frame) value (kept.2.2.2.2.2.trans count) few
      (outOfRange bound (by omega) range) out_
    rw [kept.2.2.1.trans script] at state
    exact .code path (fellPhase fixed (h.changes fixed keep (by decide) (by decide)).fewer state
      (path.direction.trans df) (by decide) next)
  rw [ite_eq_right range] at next
  obtain ⟨sigs, rfl⟩ : ∃ sigs : Nat, v = sigs := ⟨v.toNat, by omega⟩
  rw [Int.toNat_natCast] at next
  rw [BitVec.ofInt_natCast] at value
  have good : sigs ≤ keys := by omega
  obtain ⟨-, t, path, heap, keep, state⟩ := sigsGood (f := f) (fs := fs0) linked room' top
    (kept.2.1.trans frame) value (kept.2.2.2.2.2.trans count) few good vecAt readVec first last_
    (by omega) fixed.apart.reads out_
  rw [kept.2.2.1.trans script] at state
  have df1 := path.direction.trans df
  have stage := h.changes fixed keep (by decide) (by decide)
  refine .code path ?_
  by_cases missing : rows.length < keys + 3 + sigs
  · rw [ite_eq_left missing] at state
    have none : s.stack[keys + sigs + 2]? = .none := by
      rw [← items, List.getElem?_eq_none_iff, stackItems_length]
      omega
    unfold afterSigs at next
    rw [none] at next
    exact fellPhase fixed stage.fewer state df1 (by decide) next
  rw [ite_eq_right missing] at state
  obtain ⟨⟨totalAt, leftAt, indexAt⟩, pc, tls, r4, r5, r12, r13, r14, r15, r8, r1, r9, rfl⟩ := state
  have still (o : Word) (i : Nat) (far : ∀ z ∈ sigSlots, SlotsApart z (o, i)) :
      readLE t.mem (E.sp + o) i = readLE m0 (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) (spots_apartOne far))
  exact bodyPhase (q := t.regs) around.services.sha around.services.secp around.services.faithful
    around.services.helpers around.services.answers
    (around.checker before) ⟨fixed, stage, (around.spend before).notTap⟩ (around.spend before)
    within few good (by omega) ((still _ _ (by decide)).trans dropAt)
    ((still _ _ (by decide)).trans keysAt)
    totalAt leftAt indexAt ((still _ _ (by decide)).trans opcode)
    ⟨pc, r4, fun _ _ => rfl, tls, df1⟩ rfl (r5.trans (kept.2.1.trans frame)) r12
    (r13.trans (kept.2.2.2.1.trans one)) r14 r15 r1 r8 r9
    (finish_of items code (by omega) next fixed)

/-- An error exit does not depend on the number of requests. -/
private theorem failing_more {i j : Nat} (next : Failing p H lib post S base start fs E mine k i) :
    Failing p H lib post S base start fs E mine (k + j) i :=
  fun v n old room last out cap rows site r13 r15 r14 status stage =>
    next v n old room last out cap rows site r13 r15 r14 status stage.fewer

/-- The opcode byte of both forms. -/
def multiByte (verify : Bool) : UInt8 := if verify then 0xaf else 0xae

/-- OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY. In a tapscript both fail. -/
theorem multisigRuns (verify : Bool) : StackRuns 402 (multiByte verify) := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ readable done
  have fixed := around.fixed
  have h := at_.stage
  have rule : Script.Interpreter.execute c data next (Opcode.ofByte (multiByte verify)) s =
      Script.Interpreter.checkMultiSig c verify s := by cases verify <;> rfl
  have place : target (multiByte verify) = evalEntry + 3502 := by cases verify <;> rfl
  have opcode : readLE u.mem (E.sp + 180#64) 4 = codeOf verify := by
    rw [at_.opcode]
    cases verify <;> rfl
  have site := at_.site
  have items := at_.items
  have length : s.stack.length = rows.length := by rw [← items, stackItems_length]
  rw [place] at site
  rw [rule] at readable done
  by_cases tap : c.sigVersion = .tapscript
  · have refused : Script.Interpreter.checkMultiSig c verify s =
        .error .tapscriptCheckMultiSig := by
      rw [Script.Interpreter.checkMultiSig, ite_eq_left tap]
    rw [refused] at done
    exact multisigTap fixed h (around.tap.mpr tap) site done
  have old_ := tap
  have before : c.sigVersion.isPreTapscript = true := by
    revert tap
    cases c.sigVersion <;> simp [Script.SigVersion.isPreTapscript]
  have legacy := (around.spend before).versions
  have code : E.scriptCode = Script.Interpreter.scriptCode c s := by
    rw [EvalCall.scriptCode, around.code, at_.separator]
    rfl
  have element (i : Nat) (lt : i < rows.length) : s.stack[i]? =
      some (rows[rows.length - (i + 1)]'(by omega)).bytes := by
    rw [← items, List.getElem?_eq_getElem (by rw [stackItems_length]; omega), stackItems_get]
  refine keysRead around.services.helpers fixed legacy h site (fun empty => ?_) fun some => ?_
  · subst empty
    rw [Spend.checkMultiSig_empty old_ items.symm] at done
    exact failing_more done
  obtain ⟨top, rest, split⟩ : ∃ top rest, s.stack = top :: rest :=
    List.exists_cons_of_length_pos (by omega)
  have topIs : top = (rows[rows.length - 1]'(by omega)).bytes := by
    have := element 0 some
    rw [split] at this
    exact Option.some.inj this
  rw [Spend.checkMultiSig_keys old_ split, topIs] at readable done
  obtain ⟨v, number, read⟩ := Spend.readNumber_some
    (item := (rows[rows.length - 1]'(by omega)).bytes)
    fun bad => readable (by rw [bad]; rfl)
  rw [read] at readable done
  refine ⟨v, number, fun w site value same stage => ?_⟩
  have regs3 : put u.regs 3 0 3 = 0 := rfl
  refine keysTest (q := put u.regs 3 0) around.services.helpers fixed stage site at_.site.frame
    at_.site.script rfl at_.counted value (number_small number) (fun bad => ?_)
    fun keys eq few' => ?_
  · change StackHandled p H lib post S base start fs E mine k (if _ then _ else _) at done
    rw [ite_eq_left bad] at done
    exact failing_more done
  subst eq
  change StackHandled p H lib post S base start fs E mine k (if _ then _ else _) at done
  change (if _ then _ else _) ≠ _ at readable
  rw [ite_eq_right (by omega), Int.toNat_natCast] at readable done
  unfold afterKeys at readable done
  refine ⟨fun many => ?_, fun few missing => ?_, fun few enough => ?_⟩
  · rw [ite_eq_left many] at done
    exact failing_more done
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)] at done
    exact failing_more done
  rw [ite_eq_right (by omega), element (keys + 1) (by omega)] at readable done
  obtain ⟨i, number2, read2⟩ := Spend.readNumber_some
    (item := (rows[rows.length - (keys + 2)]'(by omega)).bytes) fun bad =>
      readable (by dsimp only; rw [bad]; rfl)
  refine ⟨i, number2, fun x site value dropAt keysAt same2 stage => ?_⟩
  refine sigsTest around before stage items code at_.within site at_.site.frame at_.site.script
    at_.one rfl few' value (number_small number2) dropAt keysAt (same2.trans (same.trans opcode)) ?_
  dsimp only at done
  rw [read2] at done
  exact done

end BtcLean.Impl.ISA.X86.Interpreter.Multi
