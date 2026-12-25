import BtcLean.Impl.ISA.RV64.CoreEvalMultiBody
import BtcLean.Impl.ISA.RV64.CoreEvalMultiKeys
import BtcLean.Impl.ISA.RV64.CoreEvalMultiSigsCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiTap
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode
import BtcLean.Impl.ISA.Spend.MultisigCounts

/-!
  # OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY on RV64

  Checked claims:
  * `multisigRuns`: the handler has the result of the reference for every
    stack, including the order of all errors. The two forms differ only at
    the end. In a tapscript both fail.
  * `multisigOpcode`: the general script loop can use this fact.
  * The premise about a number of more than four bytes comes from the
    contract of the loop. Core throws an exception there.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (afterKeys afterSigs matched signedCode_rule stackItems_get)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode SpendContext)
open BtcLean.Script.Interpreter (encodeBool)
open BtcLean.Secp256k1 (Point)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n i j keys sigs room outCap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {v : Int} {ctx : SpendContext}
  {c : Context} {s : ExecState} {verify : Bool} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The rule of the reference after the counts is the one of the handler. -/
theorem finish_of (items : stackItems rows = s.stack) (code : E.scriptCode =
      Script.Interpreter.scriptCode c s) (enough : keys + 3 + sigs ≤ rows.length)
    (done : StackHandled p H lib post S base start E mine k (afterSigs c verify s keys sigs)) :
    Finish p H lib post S base start E mine k (s.opCount + keys) c verify
      (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes
      ((stackItems rows).drop (keys + sigs + 3)) (matched E.scriptCode c rows keys sigs) := by
  have some : s.stack[keys + sigs + 2]? =
      .some (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes := by
    rw [← items, List.getElem?_eq_getElem (by rw [stackItems_length]; omega), stackItems_get]
    congr 3
    omega
  have same := signedCode_rule (code := E.scriptCode) (version := c.sigVersion) (rows := rows)
    (keys := keys) (sigs := sigs)
  rw [items, code] at same
  unfold afterSigs at done
  rw [some] at done
  dsimp only at done
  rw [← same, ← code, ← items] at done
  change StackHandled p H lib post S base start E mine k
    ((matched E.scriptCode c rows keys sigs).bind _) at done
  cases answer : matched E.scriptCode c rows keys sigs with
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
      exact done

/-- An error exit does not depend on the number of requests. -/
private theorem failing_more (next : Failing p H lib post S base start E mine k i) :
    Failing p H lib post S base start E mine (k + j) i :=
  fun v r n old room last out cap rows hold failed status stage =>
    next v r n old room last out cap rows hold failed status stage.fewer

/-- The number of signatures is tested, and the rest of the handler runs. -/
private theorem sigsTest (around : EvalAround p H lib S base start cell E table tx cache ctx c
      encode pair) (before : c.sigVersion.isPreTapscript = true)
    (h : Stage H S base start E mine (k + 402) u.mem (s.opCount + keys) old room last out outCap
      rows [])
    (items : stackItems rows = s.stack) (code : E.scriptCode =
      Script.Interpreter.scriptCode c s) (within : E.separator ≤ E.code.length)
    (pc : u.pc = evalEntry + 10410) (hold : EvalHold E u.regs) (extra : Regs startExtra u.regs)
    (few : keys ≤ 20) (value : readLE u.mem (E.sp + 304#64) 8 = BitVec.ofInt 64 v)
    (bound : v.natAbs < 2 ^ 31) (dropAt : readLE u.mem (E.sp + 168#64) 8 = word (keys + 2))
    (keysAt : readLE u.mem (E.sp + 120#64) 8 = word keys)
    (opcode : readLE u.mem (E.sp + 204#64) 4 = codeOf verify)
    (next : StackHandled p H lib post S base start E mine k
      (if v < 0 ∨ (keys : Int) < v then .error .sigCount else afterSigs c verify s keys v.toNat)) :
    Served p lib post u := by
  have fixed := around.fixed
  have room' := fixed.frame.room fixed.ses
  have linked := fixed.linked.work fixed.ses h.work
  have small := le_trans h.stack.fits h.stack.small
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have r20 : u.regs 20 = third := extra (20, third) (.tail _ (.head _))
  have r8 : u.regs 8 = 1 := extra (8, 1) (.head _)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  by_cases range : v < 0 ∨ (keys : Int) < v
  · rw [ite_eq_left range] at next
    obtain ⟨t, path, heap, keep, state⟩ := sigsBad linked room' r2 r19 value keysAt few
      (outOfRange bound (by omega) range) (h.exits fixed)
    exact .code path (Failing.next next fixed (h.changes fixed keep (by decide) (by decide)) hold
      state (by decide))
  rw [ite_eq_right range] at next
  obtain ⟨sigs, rfl⟩ : ∃ sigs : Nat, v = sigs := ⟨v.toNat, by omega⟩
  rw [Int.toNat_natCast] at next
  rw [BitVec.ofInt_natCast] at value
  have good : sigs ≤ keys := by omega
  obtain ⟨t, path, heap, keep, state⟩ := sigsGood linked room' r2 r9 r19 r20 value keysAt few good
    readVec fixed.vecEven h.stack.first h.stack.last (by omega) fixed.apart.reads (h.exits fixed)
  have stage := h.changes fixed keep (by decide) (by decide)
  refine .code path ?_
  by_cases missing : rows.length < keys + 3 + sigs
  · rw [ite_eq_left missing] at state
    have none : s.stack[keys + sigs + 2]? = .none := by
      rw [← items, List.getElem?_eq_none_iff, stackItems_length]
      omega
    unfold afterSigs at next
    rw [none] at next
    exact Failing.next next fixed stage hold state (by decide)
  rw [ite_eq_right missing] at state
  obtain ⟨⟨leftAt, indexAt, totalAt⟩, site, r13, r14, r16, rfl⟩ := state
  have still (o : Word) (i : Nat) (far : ∀ z ∈ sigSlots, SlotsApart z (o, i)) :
      readLE t.mem (E.sp + o) i = readLE m0 (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_map.mpr fun z mem =>
      (far z mem).spots))
  have regs (j : Nat) (own : j ∈ saved) (ne : j ≠ 26) : t.regs j = r j := by
    rw [site.kept j own]
    simp only [put_apply, ne, ↓reduceIte, ite_self]
  have holdT : EvalHold E t.regs := hold.keep fun j own => by
    simp only [evalKept, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | own
    · exact site.top.trans r2.symm
    · have facts := (by decide : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], j ∈ saved ∧ j ≠ 26) j
        (by simpa using own)
      exact regs j facts.1 facts.2
  have live : Regs (bodyLive E (out + word (24 * rows.length))) t.regs :=
    List.forall_mem_append.mpr ⟨holdT, List.forall_mem_cons.mpr
      ⟨(regs 8 (by decide) (by decide)).trans r8, List.forall_mem_cons.mpr
        ⟨(regs 20 (by decide) (by decide)).trans r20,
          List.forall_mem_singleton.mpr ((site.kept 26 (by decide)).trans rfl)⟩⟩⟩
  exact bodyPhase around.services.sha around.services.secp around.services.faithful
    around.services.helpers around.services.answers (around.checker before)
    ⟨fixed, stage, (around.spend before).notTap⟩ (around.spend before)
    within few good (by omega) ((still _ _ (by decide)).trans dropAt)
    (List.forall_mem_cons.mpr ⟨(still 120#64 8 (by decide)).trans keysAt, List.forall_mem_cons.mpr
      ⟨leftAt, List.forall_mem_singleton.mpr indexAt⟩⟩) totalAt
    ((still _ _ (by decide)).trans opcode) site.pc rfl live r13 r14 r16
    (finish_of items code (by omega) next)

/-- The opcode byte of both forms. -/
def multiByte (verify : Bool) : UInt8 := if verify then 0xaf else 0xae

/-- OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY. In a tapscript both fail. -/
theorem multisigRuns (verify : Bool) : StackRuns 402 (multiByte verify) := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ readable done
  have fixed := around.fixed
  have h := at_.stage
  have rule : Script.Interpreter.execute c data next (Opcode.ofByte (multiByte verify)) s =
      Script.Interpreter.checkMultiSig c verify s := by cases verify <;> rfl
  have place : target (multiByte verify) = evalEntry + 2060 := by cases verify <;> decide
  have opcode : readLE u.mem (E.sp + 204#64) 4 = codeOf verify := by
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
  refine keysRead around.services.helpers fixed legacy h site at_.one (fun empty => ?_)
    fun some => ?_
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
  refine ⟨v, number, fun w pc hold extra value same stage => ?_⟩
  refine keysTest around.services.helpers fixed stage pc hold extra at_.counted value
    (number_small number) (fun bad => ?_) fun keys eq few' => ?_
  · change StackHandled p H lib post S base start E mine k (if _ then _ else _) at done
    rw [ite_eq_left bad] at done
    exact failing_more done
  subst eq
  change StackHandled p H lib post S base start E mine k (if _ then _ else _) at done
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
  refine ⟨i, number2, fun x pc hold extra value dropAt keysAt same2 stage => ?_⟩
  refine sigsTest around before stage items code at_.within pc hold extra few' value
    (number_small number2) dropAt keysAt (same2.trans (same.trans opcode)) ?_
  dsimp only at done
  rw [read2] at done
  exact done

/-- The form of the same fact that the loop over the script takes. -/
theorem multisigOpcode (verify : Bool) : OpcodeRuns 402 (multiByte verify) :=
  StackRuns.opcode (by cases verify <;> exact id) (multisigRuns verify)
    (by cases verify <;> exact id)

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
