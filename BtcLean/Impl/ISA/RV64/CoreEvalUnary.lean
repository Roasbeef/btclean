import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumberCall
import BtcLean.Impl.ISA.RV64.CoreEvalNumberRun
import BtcLean.Impl.ISA.RV64.CoreEvalUnaryCode
import BtcLean.Impl.ISA.RV64.CoreEvalUnaryTable

/-!
  # The unary arithmetic opcodes on RV64

  Checked claims:
  * `unaryRuns`: OP_1ADD, OP_1SUB, OP_NEGATE, OP_ABS, OP_NOT and
    OP_0NOTEQUAL have the result of the reference. They fail with the status
    17 on an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (Context ExecState Opcode ScriptNum.read ScriptNum.encode)
open BtcLean.Script.Interpreter (unary readNumber boolNumber)

set_option maxRecDepth 65536

/-- The bytes of the unary arithmetic opcodes. -/
def unaryBytes : List UInt8 := [0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92]

/-- They share one handler. -/
theorem unaryMeaning {op : UInt8} (is : op ∈ unaryBytes) (c : Context) (data : List UInt8)
    (next : Nat) (s : ExecState) : Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      unary (unaryValue op.toNat) s ∧ handlerPlace op.toNat = 1554 := by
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
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨meaning, place⟩ := unaryMeaning is c data next s
  rw [meaning] at done numbers
  have site := at_.site
  rw [target, place] at site
  have room' := fixed.frame.room fixed.ses
  have linked := fixed.linked.work fixed.ses h.work
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec := span_part fixed.ses.write fixed.inside fixed.ses.gap
  have few := at_.few
  have code := at_.opcode
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  unfold unary at done numbers
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · rw [← at_.items] at done
    obtain ⟨t, path, failed⟩ := unaryNothing linked room' hold.all.1 hold.all.2.2.2.1 readVec
      fixed.vecEven h.stack.first (h.stack.last.trans (by simp)) hold.all.2.2.2.2.2.1
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := _) done fixed h hold failed (by decide))
  have items : s.stack = row.bytes :: stackItems front := by rw [← at_.items, stackItems_snoc]
  rw [items] at done numbers
  obtain ⟨v, read, ok, small⟩ := read_operand (bytes := row.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [ok] at done
  replace done : Checking p H lib post S base start E mine k s.opCount
      (ScriptNum.encode (unaryValue op.toNat v) :: stackItems front) := done
  rw [List.length_append, List.length_singleton] at few
  obtain ⟨header, ended, fewer, source, -, -⟩ := h.top fixed
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, same⟩ := unaryEnter linked room'
    hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven h.stack.first ended rfl fewer
    (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← same] at h code
  refine .code path (h.numberCall (vals := []) around.services.helpers fixed pc link (by decide)
    (by decide) (by decide) (by decide) to_ (i := front.length) (limit := 4) (v := v) (by simp)
    from_ minimal largest (by decide) (hold.keep kept) (by simp [Regs]) (by simp)
    (by simpa using read) fun w pc hold _ slot quiet stage => ?_)
  have opAt := (quiet 204#64 4 (by decide) (by decide)).trans code
  have is' : op.toNat ∈ [0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92] := by
    simp only [unaryBytes, List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨pcW, q, m1⟩ := w
  dsimp only at *
  subst pc
  obtain ⟨w, path1, pcW, kept, keep, value⟩ := unaryCompute
    (fixed.linked.work fixed.ses stage.work) room' around.services.numeric stage.work hold.all.1
    opAt slot small is'
  have stage := stage.changes (os := [(240#64, 8)]) fixed keep (by decide) (by decide)
  have hold := hold.keep kept
  refine .code path1 ?_
  obtain ⟨header, last, fewer, source, -, -⟩ := stage.top fixed
  obtain ⟨pc, q', m2⟩ := w
  dsimp only at *
  subst pcW
  have finish : ∀ x : State, x.pc = evalEntry + 5288 → EvalHold E x.regs →
      readLE x.mem (E.sp + 240#64) 8 = BitVec.ofInt 64 (unaryValue op.toNat v) →
      Stage H S base start E mine (k + (5 + wide (front ++ [row]).length)) x.mem s.opCount old room
        data out cap front [] →
      Served p lib post x := by
    rintro ⟨pc, q, m3⟩ pcX hold value stage
    dsimp only at *
    subst pcX
    obtain ⟨y, path2, g, call, to_, from_, push⟩ := unaryStore
      (fixed.linked.work fixed.ses stage.work) room' hold value
    exact .code path2 ((call.mem.symm ▸ stage.readyNumber (by simp; omega)).pushNumber
      around.services.numeric fixed (by decide) (by decide) (by decide) call (by decide) to_ from_
      (unaryValue_small _ small) (by omega) push
      fun w out' cap' row pc hold same _ stage => done.pushed fixed ⟨pc, hold⟩ same stage)
  refine stage.cutTop (vals := []) (back := evalEntry + 5288) fixed hold (by simp [Regs])
    (by decide) (by simp) ?_
    (fun t pc hold _ quiet stage => finish t pc hold ((quiet.1 _ _ (by decide)).trans value) stage)
    (fun t pc hold _ quiet stage => finish t pc hold ((quiet.1 _ _ (by decide)).trans value) stage)
  exact unaryPop (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 readVec writeVec
    fixed.vecEven stage.stack.first last rfl fewer source (place_even h.even front)
    (stage.topVec fixed) header.first header.stop

end BtcLean.Impl.ISA.RV64.CoreEval
