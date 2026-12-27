import BtcLean.Impl.ISA.X86.InterpreterDepthCode
import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterSmallNumberCode
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode

/-!
  # The opcodes that push a number on x86-64

  Checked claims:
  * `smallRuns`: OP_1NEGATE and OP_1 to OP_16 have the result of the
    reference.
  * `depthRuns` and `sizeRuns`: so do OP_DEPTH and OP_SIZE. OP_SIZE fails with
    the status 17 on an empty stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
  {rows : List StackRow} {post : State → Prop} {bytes : List UInt8}

/-- After the push the handler reaches the size check. -/
theorem Checking.pushed (fixed : EvalFixed p H lib S base start fs E)
    (next : Checking p H lib post S base start fs E mine k n (bytes :: stackItems rows))
    {w : State} {old out' : Word} {room cap' : Nat} {last : List UInt8} {row : StackRow}
    (site : EvalSite fs E (evalEntry + 638) w) (same : row.bytes = bytes)
    (stage : Stage H S base start E mine k w.mem n old room last out' cap' (rows ++ [row]) []) :
    Served p lib post w :=
  next.going fixed w old room last out' cap' (rows ++ [row]) site
    (by rw [stackItems_snoc, same]) stage

/-- The number that the opcode pushes. -/
private theorem smallMeaning : ∀ n < 256, 0x4f ≤ n → n ≤ 0x60 → n ≠ 0x50 →
    Opcode.ofByte (UInt8.ofNat n) = .pushNumber ((n : Int) - 80) ∧ handlerPlace n = 2232 := by
  intro n _ low high ne
  interval_cases n <;> first | exact absurd rfl ne | decide

/-- OP_1NEGATE and OP_1 to OP_16. -/
theorem smallRuns {op : UInt8} (low : 0x4f ≤ op.toNat) (high : op.toNat ≤ 0x60)
    (ne : op.toNat ≠ 0x50) : StackGrows 5 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨meaning, place⟩ := smallMeaning op.toNat op.toNat_lt low high ne
  rw [UInt8.ofNat_toNat] at meaning
  rw [meaning] at done
  have site := at_.site
  rw [target, place] at site
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have code := at_.code
  have few := at_.few
  replace done : Checking p H lib post S base start fs E mine k s.opCount
      (Script.ScriptNum.encode ((op.toNat : Int) - 80) :: stackItems rows) := at_.items ▸ done
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, g, call, slot, value, push⟩ := smallEnter (f := f) (fs := fsV) low high
    linked room' top frame script code
  exact .code path ((h.readyNumber (by omega)).pushNumber around.services.numeric fixed (by decide)
    (by decide) call (path.direction.trans df) (by decide) slot value (by omega) (by omega) push
    fun w out' cap' row site same _ stage => done.pushed fixed site same stage)

/-- OP_DEPTH. -/
theorem depthRuns : StackGrows 5 0x74 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 5648) u := at_.site
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have few := at_.few
  have count : rows.length = s.stack.length := by rw [← at_.items, stackItems_length]
  replace done : Checking p H lib post S base start fs E mine k s.opCount
      (Script.ScriptNum.encode (rows.length : Int) :: stackItems rows) := by
    rw [count, at_.items]
    exact done
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, g, call, slot, value, push⟩ := depthEnter (f := f) (fs := fsV)
    linked room' top frame script (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]))
    (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)) h.stack.first h.stack.last
    (by omega)
  exact .code path ((h.readyNumber (by omega)).pushNumber around.services.numeric fixed (by decide)
    (by decide) call (path.direction.trans df) (by decide) slot (value.trans (BitVec.ofInt_natCast
      64 _).symm)
    (by omega) (by omega) push
    fun w out' cap' row site same _ stage => done.pushed fixed site same stage)

/-- OP_SIZE. -/
theorem sizeRuns : StackGrows 5 0x82 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 5742) u := at_.site
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have few := at_.few
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  change StackHandled p H lib post S base start fsV E mine k (match s.stack with
    | [] => .error .invalidStackOperation
    | x :: _ => .ok (Script.Interpreter.push (Script.ScriptNum.encode x.length) s)) at done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · rw [← at_.items] at done
    obtain ⟨-, t, path, failed⟩ := sizeNothing (f := f) (fs := fsV) linked room' top frame vecAt
      readVec h.stack.first (h.stack.last.trans (by simp))
      (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := _) done fixed h (script ▸ failed)
      (path.direction.trans df) (by decide))
  have items : s.stack = row.bytes :: stackItems front := by rw [← at_.items, stackItems_snoc]
  rw [items] at done
  replace done : Checking p H lib post S base start fsV E mine k s.opCount
      (Script.ScriptNum.encode (row.bytes.length : Int) :: stackItems (front ++ [row])) := by
    rw [at_.items]
    exact done
  obtain ⟨header, last, small, source, -, short⟩ := h.top fixed
  rw [List.length_append, List.length_singleton] at few
  obtain ⟨-, t, path, g, call, slot, value, push⟩ := sizeEnter (f := f) (fs := fsV)
    linked room' top frame script vecAt readVec h.stack.first
    (h.stack.last.trans (by simp)) (by omega) rfl source header.first header.last
  exact .code path ((h.readyNumber (by omega)).pushNumber around.services.numeric fixed (by decide)
    (by decide) call (path.direction.trans df) (by decide) slot (value.trans (BitVec.ofInt_natCast
      64 _).symm)
    (by omega) (by simp; omega) push
    fun w out' cap' row site same _ stage => done.pushed fixed site same stage)

end BtcLean.Impl.ISA.X86.Interpreter
