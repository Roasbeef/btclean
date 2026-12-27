import BtcLean.Impl.ISA.X86.InterpreterHelperNumberCall
import BtcLean.Impl.ISA.X86.InterpreterNumberRun
import BtcLean.Impl.ISA.X86.InterpreterUnaryCode
import BtcLean.Impl.ISA.X86.InterpreterUnaryTable

/-!
  # The unary arithmetic opcodes on x86-64

  Checked claims:
  * `unaryRuns`: OP_1ADD, OP_1SUB, OP_NEGATE, OP_ABS, OP_NOT and
    OP_0NOTEQUAL have the result of the reference. They fail with the status
    17 on an empty stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode ScriptNum.read ScriptNum.encode)
open BtcLean.Script.Interpreter (unary readNumber boolNumber)

set_option maxRecDepth 65536

/-- The bytes of the unary arithmetic opcodes. -/
def unaryBytes : List UInt8 := [0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92]

/-- They share one handler. -/
theorem unaryMeaning {op : UInt8} (is : op ∈ unaryBytes) (c : Context) (data : List UInt8)
    (next : Nat) (s : ExecState) : Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      unary (unaryValue op.toNat) s ∧ handlerPlace op.toNat = 2456 := by
  simp only [unaryBytes, List.mem_cons, List.not_mem_nil, or_false] at is
  rcases is with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

/-- A result has at most 32 bits. -/
theorem unaryValue_small (op : Nat) {v : Int} (small : v.natAbs < 2 ^ 31) :
    (unaryValue op v).natAbs < 2 ^ 32 := by
  have := abs_cases v
  unfold unaryValue boolNumber
  split_ifs <;> omega

/-- A number that the reference accepts. -/
theorem read_operand {bytes : List UInt8}
    (ok : readNumber bytes ≠ .error .invalidNumber) : ∃ v : Int,
      ScriptNum.read false 4 bytes = some v ∧ readNumber bytes = .ok v ∧ v.natAbs < 2 ^ 31 := by
  unfold readNumber at ok ⊢
  cases read : ScriptNum.read false 4 bytes with
  | none => rw [read] at ok; exact absurd rfl ok
  | some v =>
    have small := Script.ScriptNum.abs_lt_of_read_eq_some read
    refine ⟨v, rfl, rfl, ?_⟩
    rw [Int.abs_eq_natAbs] at small
    exact_mod_cast small

/-- The unary arithmetic opcodes. -/
theorem unaryRuns {op : UInt8} (is : op ∈ unaryBytes) : StackGrows 5 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨meaning, place⟩ := unaryMeaning is c data next s
  rw [meaning] at done numbers
  have site := at_.site
  rw [target, place] at site
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have few := at_.few
  have code := at_.opcode
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  unfold unary at done numbers
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · rw [← at_.items] at done
    obtain ⟨-, t, path, failed⟩ := unaryNothing (f := f) (fs := fsV) linked room' top frame vecAt
      readVec h.stack.first (h.stack.last.trans (by simp))
      (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := _) done fixed h (script ▸ failed)
      (path.direction.trans df) (by decide))
  have items : s.stack = row.bytes :: stackItems front := by rw [← at_.items, stackItems_snoc]
  rw [items] at done numbers
  obtain ⟨v, read, ok, small⟩ := read_operand (bytes := row.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [ok] at done
  replace done : Checking p H lib post S base start fsV E mine k s.opCount
      (ScriptNum.encode (unaryValue op.toNat v) :: stackItems front) := done
  rw [List.length_append, List.length_singleton] at few
  obtain ⟨-, t, path, g, call, to_, from_, two, one, g5, g12⟩ := unaryEnter (f := f) (fs := fsV)
    linked room' top frame vecAt readVec h.stack.first (h.stack.last.trans (by simp))
    (count := front.length) (by omega) (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  have stage := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (stage.numberCall around.services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 216#64) (i := front.length) (limit := 4) (v := v) (by decide) (by decide)
    to_ (by simp) from_ two one (by decide) (by simpa using read) fun w site slot quiet stage => ?_)
  have regs := calleeSaved_all.mp site.kept
  have opAt := (quiet 180#64 4 (by decide) (by decide)).trans
    ((link_changes call).read (Clear.apart (r := (E.sp + 180#64, 4)) link_opcode))
  have is' : op.toNat ∈ [0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92] := by
    simp only [unaryBytes, List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨pcW, q, f, m1, fsW⟩ := w
  obtain ⟨pcE, topW, -, tls, dfW⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path1, pcW, tlsW, topW, frameW, scriptW, keep, value⟩ := unaryCompute (f := f)
    (fs := fsW) (fixed.linked.work fixed.ses stage.work) room' around.services.numeric
    (around.services.numeric.work fixed.ses stage.work).2.2 topW (regs.2.1.trans g5)
    (opAt.trans code) slot small is'
  have stage := stage.changes (os := [(216#64, 8)]) fixed keep (by decide) (by decide)
  have dfC := path1.direction.trans dfW
  replace scriptW := scriptW.trans (regs.2.2.1.trans (g12.trans script))
  refine .code path1 ?_
  obtain ⟨header, last, fewer, source, -, -⟩ := stage.top fixed
  obtain ⟨pc, q', f, m2, fsV⟩ := w
  dsimp only at *
  subst pcW tlsW
  refine stage.removed fixed dfC (unaryPop (f := f) (fs := fsV)
    (fixed.linked.work fixed.ses stage.work) room' topW frameW
    (stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec writeVec
    stage.stack.first last rfl fewer source (stage.topVec fixed) header.first header.stop)
    fun x dfX there quiet stage => ?_
  obtain ⟨pcX, tlsX, topX, frameX, scriptX⟩ := there
  replace value := (quiet 216#64 8 (by decide)).trans value
  replace scriptX := scriptX.trans scriptW
  obtain ⟨pc, q', f, m3, fsX⟩ := x
  dsimp only at *
  subst pcX tlsX
  obtain ⟨-, y, path2, g', call', to', from', push⟩ := unaryStore (f := f) (fs := fsX)
    (fixed.linked.work fixed.ses stage.work) room' topX frameX scriptX value
  exact .code path2 ((stage.readyNumber (by simp; omega)).pushNumber around.services.numeric fixed
    (by decide) (by decide) call' (path2.direction.trans dfX) (by decide) to' from'
    (unaryValue_small _ small) (by omega) push
    fun w out' cap' row site same _ stage => done.pushed fixed site same stage)

end BtcLean.Impl.ISA.X86.Interpreter
