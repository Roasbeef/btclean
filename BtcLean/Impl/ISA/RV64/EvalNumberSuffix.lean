import BtcLean.Impl.ISA.RV64.EvalNumberBegin
import BtcLean.Impl.ISA.Spend.NumberSuffix

/-!
  # The RV64 interpreter on a positive constant followed by NOPs

  The NOP loop preserves the main stack header, its fresh element
  and the separately allocated encoding of the first opcode.

  Checked claims:
  * The linked interpreter returns true with the encoded number
    after any suffix of zero through 201 OP_NOPs.
  * The stack agrees with the independent base evaluator. Live
    reads outside the two frames and stack header see exactly the
    initialization and optional status writes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base low sp guard canary data stop buf fresh : Word}
  {s t : State} {response : State → Option State} {op : UInt8} {n count : Nat}

/-- The NOP loop preserves both headers, the encoded byte and
all retained reads outside the two frames and main stack header.
This holds before either a success or an error report. -/
theorem suffixPayload (pos : 0 < n) (bound : n ≤ 16)
    (env : Positive p live m r base sp low guard canary n)
    (byte : Number.Allocation live p buf)
    (element : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds heap fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (prior : CopiedReads (retained live low) r sp m heap)
    (start : AfterRead r heap heap sp) (frame : AfterRead r heap out sp) :
    Output.Header out (r 10) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds out fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
    CopiedReads (retained live low) r sp m out := by
  have kept (a : Word) (k : Nat) (child : DisjointRead (sp + -112) 112 a k)
      (high : DisjointRead sp 1744 a k) : readLE out a k = readLE heap a k :=
    (frame a k child high).trans (start a k child high).symm
  have same {a b c d : Word} (h : Output.Header heap a b c d)
      (child : DisjointRead (sp + -112) 112 a 24) (high : DisjointRead sp 1744 a 24) :
      Output.Header out a b c d :=
    h.after fun i hi => kept _ _ (child.field i 8 hi) (high.field i 8 hi)
  have top : sp = low + 144 := env.number.stack
  have span : Span live (sp + -112) 112 := by
    rw [readerBase top]
    exact env.move.frame
  have stack := same header (by rw [readerBase top]; exact env.move.stackVec.2.2.2.2.1)
    env.reserved.away.flip
  have stored : Output.Holds out fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
    refine ⟨same item.1 (element.1.apart (span.mono (fun _ h => .inl h)))
      (element.1.apart (env.reserved.frame.mono (fun _ h => .inl h))), ?_⟩
    intro i hi
    apply Eq.trans _ (item.2 i hi)
    rw [encode_positive pos bound, List.length_singleton] at hi
    have val := kept _ _ ((byte.1.apart span).field i 1 (by omega))
      ((byte.1.apart env.reserved.frame).field i 1 (by omega))
    rw [readByte, readByte] at val
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) val
  exact ⟨stack, stored, fun a k region child high obj =>
    (kept a k child high).trans (prior a k region child high obj)⟩

/-- The suffix preserves both freshly allocated objects and the
updated stack header. Clearing the optional status word therefore
leaves the same encoded number on the stack. -/
theorem suffixResult (pos : 0 < n) (bound : n ≤ 16)
    (env : Positive p live m r base sp low guard canary n)
    (byte : Number.Allocation live p buf)
    (element : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds heap fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (prior : CopiedReads (retained live low) r sp m heap)
    (start : AfterRead r heap heap sp) (finish : Unchanged r heap sp t) :
    Success p live r m low sp n buf fresh t := by
  obtain ⟨pc, restored, ok, out, frame, done⟩ := finish
  have top : sp = low + 144 := env.number.stack
  obtain ⟨stack, stored, reads⟩ :=
    suffixPayload pos bound env byte element header item prior start frame
  obtain ⟨head, holds⟩ := clearNumber pos bound env.reserved byte element stack stored
  refine ⟨pc, restored, ok, byte, element, ?_⟩
  rw [done]
  refine ⟨head, holds, ?_⟩
  intro a k region below parent obj
  have child : DisjointRead (sp + -112) 112 a k := by
    rw [readerBase top]
    exact below.storeField 32 112 (by decide)
  apply sameClear
  intro i hi
  have fits : i + 1 ≤ k := by omega
  have val := reads _ _ ((retainedSpan region below).field i 1 fits)
    (child.field i 1 fits) (parent.field i 1 fits) (obj.field i 1 fits)
  rw [readByte, readByte] at val
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) val

/-- The first positive small integer allocates exactly one encoded
byte and one stack element. Zero through 201 following NOPs leave
that element in place through the checked interpreter return. -/
theorem returns_numberSuffix
    (prog : Program p m base sp guard canary r data stop (op :: List.replicate count 97))
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low guard canary n)
    (extra : Copy.Suffix p (retained live low) m r base sp data (count + 1))
    (status : r 16 ≠ 0 → DisjointRead low 144 (r 16) 4)
    (runtime : Allocations p live response base low ⟨base, r, m⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Success p live r m low sp n buf fresh after := by
  cases count with
  | zero => exact returns_positive prog pos bound opcode env runtime
  | succ k =>
    have more := prog
    rw [List.replicate_succ] at more
    obtain ⟨s, buf, fresh, run, byte, element, header, item, prior, waiting, saved, exit⟩ :=
      beginSuffix more (by simp; omega) pos bound opcode env runtime
    have start := extra.restartWith env.separate (fun nz =>
      ⟨retainedSpan (env.reserved.status nz).1 (status nz), (env.reserved.status nz).2⟩) prior
    have factor := env.safe.inv
    simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at factor
    have inputs := extra.nopInputsWith (retainedSpan factor.1 factor.2.1)
      env.reserved.factor prior header
    have parse := Script.Interpreter.Token.read_of_lt (op := op) (by omega)
      (List.replicate (k + 1) 97)
    have reader := extra.reader.mono (fun _ h => h.1)
    have code := run.mapped prog.reader.code prog.reader.exec reader
    have size : (op :: List.replicate (k + 1) 97).length = k + 1 + 1 := by simp
    rw [← size] at extra
    obtain ⟨before, after, path, ret, step, result⟩ :=
      Copy.Suffix.loopWith prog inputs start (fun trace =>
        extra.readWith prog prior start parse (trace.mapped code prog.reader.exec.2))
        waiting exit (by omega)
    exact ⟨before, after, buf, fresh, run.append path, ret, step,
      suffixResult pos bound env byte element header item prior start result⟩

/-- Every small positive number followed by up to 201 NOPs leaves
the same item in the linked interpreter and the base evaluator. -/
theorem Success.refinesSuffix (ok : Success p live r m low sp n buf fresh t)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    ∃ item, Script.eval flags .base checker 0 (op :: List.replicate count 97) [] = .ok [item] ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh buf (buf + 1) item := by
  obtain ⟨_, _, _, _, _, header, holds, _⟩ := ok
  exact ⟨_, Spend.eval_numberSuffix flags checker limit pos bound opcode, header, holds⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
