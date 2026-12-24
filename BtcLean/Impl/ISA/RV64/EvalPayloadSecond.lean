import BtcLean.Impl.ISA.RV64.EvalPayloadFollowing

/-!
  # The second linked token call after a nonempty push on RV64

  Checked claims:
  * The prefix starts at the interpreter entry and runs the actual
    reader allocation and stack insertion before the next reader call.
  * The second call points into the original script and receives
    the exact nonempty suffix, the reader vector and the same script end.
  * The independent evaluator continues on those bytes with one item
    and opcode position one, including when the next token is malformed.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn base sp guard canary data stop ptr buf fresh : Word}
  {r : Nat → Word} {m : Memory} {t : State} {token : Script.Token}
  {op next : UInt8} {tail rest : List UInt8}

/-- The first nonempty push reaches a second reader call at the exact
unread suffix. The reader, stack header and element retain their original
allocations and the caller's protected memory is still available. -/
theorem secondReader
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (allocations : Allocations p live response (bias + coreRV64EvalScriptBase) sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (lib : Library p live response bias fn sp r m token.data.length)
    (object : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (stack : DisjointRead (r 10) 24 (r 11) 32)
    (away : DisjointRead (r 10) 24 data (op :: tail).length) :
    let base := bias + coreRV64EvalScriptBase
    ∃ buf fresh ptr entry copied loop call,
      Allocated p live response base sp buf token.data.length ⟨base, r, m⟩ entry ∧
      Insertion p live response base fn sp buf fresh ptr token.data.length entry copied ∧
      Heap.Fresh live p.readable p.writable 0 0 buf token.data.length ∧
      StackMove.Allocation (withBuffer live buf token.data.length) p fresh ∧
      Heap.Fresh (StackCopy.withHeader (withBuffer live buf token.data.length) fresh)
        p.readable p.writable 0 0 ptr token.data.length ∧
      CheckedTrace p copied loop ∧
      Following p live base sp guard canary (data + word token.byteSize) stop
        buf fresh ptr r token.data m loop ∧
      ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest) ∧
      EndAt loop.mem (r 11) stop ∧ CheckedTrace p loop call ∧
      ReaderCall base loop.regs loop.mem call ∧
      Text.Mapped call.pc TokenizerImages.coreRV64GetOp call.mem := by
  obtain ⟨buf, ⟨pc, regs, mem⟩, first, state, refs, policy⟩ :=
    readyWithRefs prog env copy maximum readable small off parse pos size runtime
  have loc := state.1
  dsimp only at loc
  subst pc
  have setup := state
  obtain ⟨_, _, _, dst, _, _, _, _, _, _, _, _, _, empty, reader, payload,
    inputs, heap, saved, frame, exit, kept, _⟩ := setup
  obtain ⟨header, bytes⟩ := allocations _ _ first rfl reader
  have bulk := lib.after first copy.copy.write frame kept reader
  obtain ⟨fresh, ptr, t, calls, alloc, storage, filled⟩ :=
    insert inputs (dst.symm ▸ empty) payload reader pos size header bytes bulk
  have more : (data + word token.byteSize).toNat < stop.toNat := by
    obtain ⟨_, _, suffix, count⟩ := Script.Token.read_consumes parse
    have view := prog.view.drop (k := token.byteSize) (by omega)
    rw [← suffix] at view
    exact view.live
  obtain ⟨⟨addr, rs, out⟩, trace, active⟩ :=
    following env copy prog.ready.text more first state refs policy calls filled
  have snapshot := active
  obtain ⟨site, ⟨top, _, _, _, obj, _⟩, _, _, _, endReg, slots, _, _, _, _, _, _, _, _, _,
    effects, _⟩ := snapshot
  dsimp only at site top obj endReg slots effects
  subst addr
  obtain ⟨endAt, view⟩ := effects.suffix prog object low stack env.script away parse
  unfold Allocated at first
  have mapped {a : Word} {code : Array (BitVec 8)}
      (image : Text.Mapped a code m) (ex : TextAccess p a code.size)
      (span : Span live a code.size) : Text.Mapped a code out :=
    trace.mapped (calls.mapped (first.mapped image ex span) ex span) ex.2
  have image := mapped prog.ready.text prog.ready.exec copy.reserved.image
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have prefixMap := region_mapped image 0 1408
  have fetch := region_span prog.ready.exec.2 fits
  rw [BitVec.add_zero] at prefixMap fetch
  have text : TextAccess p (bias + coreRV64EvalScriptBase) body.size :=
    ⟨prog.ready.exec.1, fetch⟩
  obtain ⟨u, invoke, args⟩ := callReader (r := rs) prefixMap (top.symm ▸ prog.access)
    (top.symm ▸ prog.aligned) (top.symm ▸ slots) (by rw [obj, endReg]; exact endAt)
    (obj.symm ▸ prog.size) (obj.symm ▸ prog.ptr) text
  refine ⟨buf, fresh, ptr, _, t, _, u, first, calls, reader, alloc, storage,
    trace, active, view, endAt, invoke, args, ?_⟩
  rw [args.1, args.2.2.2.2.2.2.1]
  exact mapped prog.reader.code prog.reader.exec env.reader

open BtcLean.Script BtcLean.Script.Interpreter

/-- The independent base evaluator continues with the payload in the
one-element stack recorded at the linked interpreter's loop head. -/
theorem Following.refines
    (state : Following p live base sp guard canary (data + word token.byteSize) stop
      buf fresh ptr r token.data m t)
    (parse : Token.read op tail = some (token, next :: rest))
    (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (flags : Flags) (checker : SignatureChecker) :
    Script.evalState flags .base checker 0 (op :: tail) [] =
      Interpreter.run ⟨flags, .base, checker, op :: tail⟩ (next :: rest)
        { ExecState.initial [] 0 with stack := [token.data], opcodePosition := 1 } ∧
    t.regs 23 = 1 ∧ Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds t.mem fresh ptr (ptr + word token.data.length) token.data := by
  obtain ⟨_, _, _, index, _, _, _, _, _, _, _, _, _, _, header, item, _⟩ := state
  refine ⟨?_, index, header, item⟩
  simp only [evalState]
  simp only [List.length_cons] at small
  rw [ite_eq_right (by simp; omega), run_cons_of_read _ parse,
    step_push (push parse pos) size rfl (by simp [ExecState.initial])]
  rfl

end BtcLean.Impl.ISA.RV64.Eval.Payload
