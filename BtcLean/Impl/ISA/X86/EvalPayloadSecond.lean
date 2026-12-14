import BtcLean.Impl.ISA.X86.EvalPayloadInvoke

/-!
  # A nonterminal push through the second x86-64 reader call

  The first read and stack insertion both start from the real entry.
  The second call may see a valid token or a malformed suffix.

  Checked claims:
  * The checked trace reaches GetScriptOp with the exact remaining bytes.
  * The interpreter and the independent evaluator agree on the first item.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8}

/-- After a complete push of one to 520 bytes the interpreter invokes
GetScriptOp again on the remaining bytes. Both vectors, the caller's
save area and the initial status writes survive. -/
theorem secondReader
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreAMD64EvalScriptBase) sp low
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (allocations : Allocations p live response (bias + coreAMD64EvalScriptBase) sp low
      token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩)
    (lib : Library p live response bias fn sp low err r m token.data.length) :
    let base := bias + coreAMD64EvalScriptBase
    let cursor := data + word token.byteSize
    ∃ buf fresh ptr entry copied loop call,
      Allocated p live response base sp low buf token.data.length
        ⟨base, r, f, m, fs⟩ entry ∧
      Insertion p live response base fn low buf fresh ptr token.data.length entry copied ∧
      DataAllocation live p buf token.data.length ∧
      StackMove.Allocation (withBuffer live buf token.data.length) p fresh ∧
      DataAllocation (withHeader (withBuffer live buf token.data.length) fresh)
        p ptr token.data.length ∧
      CheckedTrace p copied loop ∧
      Following p live base sp low fs err ret cursor stop buf fresh ptr r token.data m loop ∧
      ScriptRange loop.mem cursor stop (next :: rest) ∧ EndAt loop.mem (r 6) stop ∧
      CheckedTrace p loop call ∧
      SecondCall base sp fs cursor stop buf token.data.length (next :: rest) loop call := by
  obtain ⟨buf, ⟨pc, regs, flags, mem, seg⟩, first, facts, state⟩ :=
    readyWithCounters prog env empty apart small off parse pos size runtime
  have loc := state.1
  have thread := state.2.1
  dsimp only at loc thread
  subst pc seg
  have setup := state
  obtain ⟨_, _, _, _, _, _, dst, _, _, _, _, _, _, _, nulls, reader, payload,
    inputs, heap, frame, exit, kept⟩ := setup
  obtain ⟨header, bytes⟩ := allocations _ _ first rfl reader
  have bulk := lib.after first env frame kept reader
  obtain ⟨fresh, ptr, t, calls, alloc, storage, filled⟩ :=
    insert inputs (dst.symm ▸ nulls) payload reader pos size header bytes bulk
  have more : (data + word token.byteSize).toNat < stop.toNat := by
    obtain ⟨_, _, suffix, count⟩ := Script.Token.read_consumes parse
    have view := prog.view.drop (k := token.byteSize) (by omega)
    rw [← suffix] at view
    exact view.live
  obtain ⟨_, loop, trace, active⟩ :=
    following env prog.ready.text more first state facts calls alloc storage filled
  unfold Allocated at first
  have mapped {a : Word} {code : Array (BitVec 8)}
      (text : Mapped a code m) (ex : UserSpan p.executable a code.size)
      (span : Span live a code.size) : Mapped a code loop.mem :=
    preserve trace (calls.mapped (first.mapped text ex (env.liveText span ex)) ex span) ex
  have image := mapped prog.ready.text prog.ready.exec env.reserved.image
  obtain ⟨endAt, view, resources⟩ := active.2.2.2.1.suffix prog env object parse
    (mapped prog.reader.code prog.reader.exec env.reader)
  obtain ⟨_, call, path, args⟩ := active.invoke prog image endAt view resources
  exact ⟨buf, fresh, ptr, _, t, loop, call, first, calls, reader, alloc, storage,
    trace, active, view, endAt, path, args⟩

open BtcLean.Script BtcLean.Script.Interpreter

/-- The base evaluator continues with the same nonempty suffix,
one copied item and opcode position one. -/
theorem Following.refines
    (state : Following p live base sp low fs err ret (data + word token.byteSize) stop
      buf fresh ptr r token.data m t)
    (parse : Token.read op tail = some (token, next :: rest))
    (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (flags : Script.Flags) (checker : SignatureChecker) :
    Script.evalState flags .base checker 0 (op :: tail) [] =
      Interpreter.run ⟨flags, .base, checker, op :: tail⟩ (next :: rest)
        { ExecState.initial [] 0 with stack := [token.data], opcodePosition := 1 } ∧
    (readLE t.mem (sp + 108#64) 4).truncate 32 = 1 ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = 0 ∧
    Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds t.mem fresh ptr (ptr + word token.data.length) token.data := by
  have frame := state.2.2.2.1
  refine ⟨?_, frame.position, frame.count, frame.header, frame.item⟩
  simp only [evalState]
  simp only [List.length_cons] at small
  rw [ite_eq_right (by simp; omega), run_cons_of_read _ parse,
    step_push (push parse pos) size rfl (by simp [ExecState.initial])]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Payload
