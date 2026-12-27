import BtcLean.Impl.ISA.RV64.CoreEvalDepthCode
import BtcLean.Impl.ISA.RV64.CoreEvalDropRun
import BtcLean.Impl.ISA.RV64.CoreEvalSmallNumberCode

/-!
  # The opcodes that push a number on RV64

  Checked claims:
  * `smallRuns`: OP_1NEGATE and OP_1 to OP_16 have the result of the
    reference.
  * `depthRuns` and `sizeRuns`: so do OP_DEPTH and OP_SIZE. OP_SIZE fails with
    the status 17 on an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
  {rows : List StackRow} {post : State → Prop} {bytes : List UInt8}

/-- After the push the handler reaches the size check. -/
theorem Checking.pushed (fixed : EvalFixed p H lib S base start cell E)
    (next : Checking p H lib post S base start E mine k n (bytes :: stackItems rows))
    {w : State} {old out' : Word} {room cap' : Nat} {last : List UInt8} {row : StackRow}
    (site : EvalSite E (evalEntry + 460) w) (same : row.bytes = bytes)
    (stage : Stage H S base start E mine k w.mem n old room last out' cap' (rows ++ [row]) []) :
    Served p lib post w :=
  next.going fixed w old room last out' cap' (rows ++ [row]) site
    (by rw [stackItems_snoc, same]) stage

/-- The number that the opcode pushes. -/
private theorem smallMeaning : ∀ n < 256, 0x4f ≤ n → n ≤ 0x60 → n ≠ 0x50 →
    Opcode.ofByte (UInt8.ofNat n) = .pushNumber ((n : Int) - 80) ∧ handlerPlace n = 1420 := by
  intro n _ low high ne
  interval_cases n <;> first | exact absurd rfl ne | decide

/-- OP_1NEGATE and OP_1 to OP_16. -/
theorem smallRuns {op : UInt8} (low : 0x4f ≤ op.toNat) (high : op.toNat ≤ 0x60)
    (ne : op.toNat ≠ 0x50) : StackGrows 5 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨meaning, place⟩ := smallMeaning op.toNat op.toNat_lt low high ne
  rw [UInt8.ofNat_toNat] at meaning
  rw [meaning] at done
  have site := at_.site
  rw [target, place] at site
  replace done : Checking p H lib post S base start E mine k s.opCount
      (Script.ScriptNum.encode ((op.toNat : Int) - 80) :: stackItems rows) := at_.items ▸ done
  have copy := at_.copy
  have few := at_.few
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, g, call, slot, value, push⟩ := smallEnter low high
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold copy
  exact .code path ((call.mem.symm ▸ h.readyNumber (by omega)).pushNumber around.services.numeric
    fixed (by decide) (by decide) (by decide) call (by decide) slot value (by omega) few push
    fun w out' cap' row pc hold same _ stage => done.pushed fixed ⟨pc, hold⟩ same stage)

/-- OP_DEPTH. -/
theorem depthRuns : StackGrows 5 0x74 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite E (evalEntry + 4842) u := at_.site
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have few := at_.few
  have count : rows.length = s.stack.length := by rw [← at_.items, stackItems_length]
  replace done : Checking p H lib post S base start E mine k s.opCount
      (Script.ScriptNum.encode (rows.length : Int) :: stackItems rows) := by
    rw [count, at_.items]
    exact done
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, g, call, slot, value, push⟩ := depthEnter
    (fixed.linked.work fixed.ses h.work) room' hold readVec fixed.vecEven h.stack.first
    h.stack.last (by omega) (fixed.third.now h.work) fixed.third.read
  refine .code path ((call.mem.symm ▸ h.readyNumber (by omega)).pushNumber around.services.numeric
    fixed (by decide) (by decide) (by decide) call (by decide) slot
    (value.trans (BitVec.ofInt_natCast 64 _).symm) (by omega) few push
    fun w out' cap' row pc fin same _ stage => ?_)
  obtain ⟨pcW, q, m'⟩ := w
  obtain ⟨hold, ratio⟩ := fin
  dsimp only at *
  subst pc
  refine Checking.done stage hold (depthCounted (fixed.linked.work fixed.ses stage.work) room'
    hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven stage.stack.first stage.stack.last
    (by simp; omega) (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) ratio) ?_
  rw [stackItems_snoc, same]
  exact done

/-- OP_SIZE. -/
theorem sizeRuns : StackGrows 5 0x82 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite E (evalEntry + 3438) u := at_.site
  have room' := fixed.frame.room fixed.ses
  have linked := fixed.linked.work fixed.ses h.work
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have few := at_.few
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  change StackHandled p H lib post S base start E mine k (match s.stack with
    | [] => .error .invalidStackOperation
    | x :: _ => .ok (Script.Interpreter.push (Script.ScriptNum.encode x.length) s)) at done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · rw [← at_.items] at done
    obtain ⟨t, path, failed⟩ := sizeNothing linked room' hold.all.1 hold.all.2.2.2.1 readVec
      fixed.vecEven h.stack.first (h.stack.last.trans (by simp)) hold.all.2.2.2.2.2.1
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := _) done fixed h hold failed (by decide))
  have items : s.stack = row.bytes :: stackItems front := by rw [← at_.items, stackItems_snoc]
  rw [items] at done
  replace done : Checking p H lib post S base start E mine k s.opCount
      (Script.ScriptNum.encode (row.bytes.length : Int) :: stackItems (front ++ [row])) := by
    rw [at_.items]
    exact done
  obtain ⟨header, ended, small, source, -, short⟩ := h.top fixed
  obtain ⟨t, path, g, call, slot, value, push⟩ := sizeEnter linked room' hold readVec
    fixed.vecEven h.stack.first ended rfl small source (place_even h.even front) header.first
    header.last
  exact .code path ((call.mem.symm ▸ h.readyNumber (by omega)).pushNumber around.services.numeric
    fixed (by decide) (by decide) (by decide) call (by decide) slot
    (value.trans (BitVec.ofInt_natCast 64 _).symm) (by omega) few push
    fun w out' cap' row pc hold same _ stage => done.pushed fixed ⟨pc, hold⟩ same stage)

end BtcLean.Impl.ISA.RV64.CoreEval
