import BtcLean.Impl.ISA.Spend.MultisigLong
import BtcLean.Impl.ISA.X86.InterpreterMultiRun
import BtcLean.Impl.ISA.X86.InterpreterThrows

/-!
  # OP_CHECKMULTISIG with a count that is too long on x86-64

  Checked claims:
  * `multisigThrows`: OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY end the
    script with the status 1 if the number of keys has more than four
    bytes, or if the number of signatures has after the checks of the
    number of keys.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode ScriptNum.read)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n keys room outCap : Nat} {last : List UInt8} {rows : List StackRow} {q : Nat → Word}
  {u : State} {post : State → Prop}

/-- The number of keys is too long. -/
private theorem keysThrow (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E) (legacy : E.version = 0 ∨ E.version = 1)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out outCap rows [])
    (site : EvalSite fs E (evalEntry + 3502) u) (some : 0 < rows.length)
    (bad : ScriptNum.read false 4 (rows[rows.length - 1]'(by omega)).bytes = none)
    (done : Failing p H lib post S base start fs E mine k 1) : Served p lib post u := by
  have small := le_trans h.stack.fits h.stack.small
  have versionAt := h.cells (168#64, 4, E.version) (by simp [EvalCall.cells])
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have minimal := h.cells (67#64, 1, 0) (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, frame, script, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, heap, keep, state⟩ := enter (f := f) (fs := fs0)
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) top frame
    versionAt legacy vecAt (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47))
    h.stack.first h.stack.last (by omega) minimal (h.countExits fixed)
  rw [ite_eq_right (by omega)] at state
  obtain ⟨call, -, a6, -, a1⟩ := state
  exact .code path (((h.changes fixed keep (by decide) (by decide)).changes fixed
    (link_changes call) (by decide) (by decide)).numberThrow throwing helpers fixed (by decide)
    call (path.direction.trans df) (by omega) a6 a1 bad (by simpa [put_apply] using frame)
    (by simpa [put_apply] using script) done)

/-- The number of signatures is too long. -/
private theorem sigsThrow (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out outCap rows [])
    (site : CallSite E.sp fs q (evalEntry + 3591) u) (frame : q 5 = E.sp + 1840#64)
    (script : q 12 = E.script) (zero : q 3 = 0) (counted : n ≤ 201) (few : keys ≤ 20)
    (value : readLE u.mem (E.sp + 272#64) 8 = BitVec.ofInt 64 (keys : Int))
    (passed : n + keys ≤ 201) (enough : keys + 2 ≤ rows.length)
    (bad : ScriptNum.read false 4 (rows[rows.length - (keys + 2)]'(by omega)).bytes = none)
    (done : Failing p H lib post S base start fs E mine k 1) : Served p lib post u := by
  have small := le_trans h.stack.fits h.stack.small
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have kept := calleeSaved_all.mp site.kept
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, whole, rfl, df⟩ := site
  dsimp only at *
  rw [BitVec.ofInt_natCast] at value
  obtain ⟨-, t, path, heap, keep, ops, state⟩ := keysGood (f := f) (fs := fs0)
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) top
    (kept.2.1.trans frame) (kept.1.trans zero) value few h.count counted vecAt
    (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)) h.stack.first h.stack.last
    (by omega) fixed.apart.reads (h.countExits fixed)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at state
  obtain ⟨-, -, call, -, a6, -, a1⟩ := state
  have stage : Stage H S base start E mine (k + 3) heap (n + keys) old room last out outCap rows
      [] := by
    have order : Changes (spots E.sp ((100#64, 4) :: [(28#64, 4), (44#64, 4), (56#64, 8)])) m0
        heap := keep.mono (by simp only [spots, keySlots]; simp)
    obtain ⟨mid, one, two⟩ := Changes.last order
    exact (h.changes fixed one (by decide) (by decide)).recount fixed two ops
  exact .code path ((stage.changes fixed (link_changes call) (by decide) (by decide)).numberThrow
    throwing helpers fixed (by decide) call (path.direction.trans df) (by omega) a6 a1 bad
    (by simpa [put_apply] using kept.2.1.trans frame)
    (by simpa [put_apply] using kept.2.2.1.trans script) done)

/-- One count of OP_CHECKMULTISIG or OP_CHECKMULTISIGVERIFY is too long. -/
theorem multisigThrows (verify : Bool) : StackThrows (multiByte verify) := by
  intro p H F lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have fixed := around.fixed
  have h := at_.stage
  have rule : Script.Interpreter.execute c data next (Opcode.ofByte (multiByte verify)) s =
      Script.Interpreter.checkMultiSig c verify s := by cases verify <;> rfl
  have place : target (multiByte verify) = evalEntry + 3502 := by cases verify <;> rfl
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
  refine keysRead around.services.helpers fixed legacy h site
    (fun empty => by rw [empty] at some; cases some) fun _ => ⟨keys, number,
      fun w site value _ stage => ?_⟩
  exact sigsThrow (q := put u.regs 3 0) throwing around.services.helpers fixed stage site
    at_.site.frame at_.site.script rfl at_.counted few value passed (by omega) bad done

end BtcLean.Impl.ISA.X86.Interpreter.Multi
