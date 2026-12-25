import BtcLean.Impl.ISA.RV64.CoreEvalMultiRun
import BtcLean.Impl.ISA.RV64.CoreEvalThrows
import BtcLean.Impl.ISA.Spend.MultisigLong

/-!
  # OP_CHECKMULTISIG with a count that is too long on RV64

  Checked claims:
  * `multisigThrows`: OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY end the
    script with the status 1 if the number of keys has more than four
    bytes, or if the number of signatures has after the checks of the
    number of keys.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (stackItems_get)
open BtcLean.Script (Opcode ScriptNum.read)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n keys room outCap : Nat} {last : List UInt8} {rows : List StackRow}
  {u : State} {post : State → Prop}

/-- The registers of EvalScript are callee-saved, and the handler changes
only X20. -/
private theorem held {g r : Nat → Word} {t : State} {m : Memory} {f back : Word}
    (hold : EvalHold E r) (call : Calling E.sp g m f back t)
    (same : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], g j = r j) : EvalHold E t.regs := by
  refine hold.keep fun j own => ?_
  simp only [evalKept, List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | own
  · exact call.top.trans hold.all.1.symm
  · have own : j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27] := by simpa using own
    exact (call.kept j ((by decide : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], j ∈ saved) j
      own)).trans (same j own)

/-- The number of keys is too long. -/
private theorem keysThrow (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E) (legacy : E.version = 0 ∨ E.version = 1)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out outCap rows [])
    (site : EvalSite E (evalEntry + 2060) u) (some : 0 < rows.length)
    (bad : ScriptNum.read false 4 (rows[rows.length - 1]'(by omega)).bytes = none)
    (done : Failing p H lib post S base start E mine k 1) : Served p lib post u := by
  have small := le_trans h.stack.fits h.stack.small
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨pc, hold⟩ := site
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, -⟩ := hold.all
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, state⟩ := enter (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) r2 r9 r19 r21 legacy readVec fixed.vecEven h.stack.first
    h.stack.last (by omega) (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
    (fixed.third.now h.work) fixed.third.read (h.exits fixed)
  rw [ite_eq_right (by omega)] at state
  obtain ⟨call, -, a1, -, a3⟩ := state
  rw [← call.mem] at h
  exact .code path (h.numberThrow throwing helpers fixed (by decide) call.pc call.link (by omega)
    a1 a3 (held hold call fun j own => by
      simp [put_apply, (by decide : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], j ≠ 20) j own])
    bad done)

/-- The number of signatures is too long. -/
private theorem sigsThrow (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out outCap rows [])
    (pc : u.pc = evalEntry + 2114) (hold : EvalHold E u.regs) (extra : Regs startExtra u.regs)
    (counted : n ≤ 201) (value : readLE u.mem (E.sp + 296#64) 8 = BitVec.ofInt 64 (keys : Int))
    (few : keys ≤ 20) (passed : n + keys ≤ 201) (enough : keys + 2 ≤ rows.length)
    (bad : ScriptNum.read false 4 (rows[rows.length - (keys + 2)]'(by omega)).bytes = none)
    (done : Failing p H lib post S base start E mine k 1) : Served p lib post u := by
  have small := le_trans h.stack.fits h.stack.small
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have ops := h.count
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, -⟩ := hold.all
  have r20 : u.regs 20 = third := extra (20, third) (.tail _ (.head _))
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  rw [BitVec.ofInt_natCast] at value
  obtain ⟨t, path, heap, keep, ops', state⟩ := keysGood (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) r2 r9 r19 r20 value few ops counted readVec fixed.vecEven
    h.stack.first h.stack.last (by omega) fixed.apart.reads
    (h.cells (104#64, 8, 0) (by simp [EvalCall.cells])) (h.exits fixed)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at state
  obtain ⟨-, -, call, -, a1, -, a3⟩ := state
  have stage : Stage H S base start E mine (k + 3) heap (n + keys) old room last out outCap rows
      [] := by
    have order : Changes (spots E.sp ((72#64, 8) :: [(120#64, 8), (168#64, 8)])) m0 heap := keep
    obtain ⟨mid, one, two⟩ := Changes.last order
    exact (h.changes fixed one (by decide) (by decide)).recount fixed two ops'
  rw [← call.mem] at stage
  exact .code path (stage.numberThrow throwing helpers fixed (by decide) call.pc call.link
    (by omega) a1 a3 (held hold call fun _ _ => rfl) bad done)

/-- One count of OP_CHECKMULTISIG or OP_CHECKMULTISIGVERIFY is too long. -/
theorem multisigThrows (verify : Bool) : StackThrows (multiByte verify) := by
  intro p H F lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have fixed := around.fixed
  have h := at_.stage
  have rule : Script.Interpreter.execute c data next (Opcode.ofByte (multiByte verify)) s =
      Script.Interpreter.checkMultiSig c verify s := by cases verify <;> rfl
  have place : target (multiByte verify) = evalEntry + 2060 := by cases verify <;> decide
  have site := at_.site
  have items := at_.items
  have length : s.stack.length = rows.length := by rw [← items, stackItems_length]
  rw [place] at site
  rw [rule] at bad
  obtain ⟨tap, item, rest, split, bad⟩ := Spend.checkMultiSig_long bad
  have before : c.sigVersion.isPreTapscript = true := by
    revert tap
    cases c.sigVersion <;> simp [Script.SigVersion.isPreTapscript]
  have legacy := (around.spend before).versions
  have element (i : Nat) (lt : i < rows.length) : s.stack[i]? =
      some (rows[rows.length - (i + 1)]'(by omega)).bytes := by
    rw [← items, List.getElem?_eq_getElem (by rw [stackItems_length]; omega), stackItems_get]
  have some : 0 < rows.length := by rw [← length, split]; simp
  have first : item = (rows[rows.length - 1]'(by omega)).bytes := by
    have := element 0 some
    rw [split] at this
    exact Option.some.inj this
  subst first
  rcases bad with bad | ⟨keys, count, number, few, passed, at_', bad⟩
  · exact keysThrow throwing around.services.helpers fixed legacy h site some bad done
  have enough : keys + 1 < rows.length := by
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp at_').1
  rw [element _ enough] at at_'
  obtain rfl := Option.some.inj at_'
  refine keysRead around.services.helpers fixed legacy h site at_.one
    (fun empty => by rw [empty] at some; cases some) fun _ => ⟨keys, number,
      fun w pc hold extra value _ stage => ?_⟩
  exact sigsThrow throwing around.services.helpers fixed stage pc hold extra at_.counted value few
    passed (by omega) bad done

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
