import BtcLean.Impl.ISA.RV64.EvalNumberSuffix
import BtcLean.Impl.ISA.RV64.EvalSuffixOverLimit

/-!
  # RV64 count failure after a positive numeric push

  A leading OP_1 through OP_16 allocates a one-byte payload and a
  stack element. The same reader and count check handle the last
  NOP as on the path beginning with OP_0.

  Checked claims:
  * The linked interpreter reports false and optional status six
    on the 202nd NOP, with both stack headers available for cleanup.
  * The two allocation responses suffice through the checked return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {r : Nat → Word} {base low sp guard canary data stop : Word}
  {response : State → Option State} {op : UInt8} {n : Nat}

/-- Following OP_1 through OP_16 with exactly 202 NOPs makes the
interpreter return false with optional status six. The verifier
can still read the headers of the one-byte allocation and item. -/
theorem returns_numberOverLimit
    (prog : Program p m base sp guard canary r data stop (op :: List.replicate 202 97))
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low guard canary n)
    (extra : Copy.Suffix p (retained live low) m r base sp data 203)
    (status : r 16 ≠ 0 → DisjointRead low 144 (r 16) 4)
    (runtime : Allocations p live response base low ⟨base, r, m⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
      OverItem (retained live low) r m sp fresh buf (buf + 1) after := by
  have more := prog
  rw [show 202 = 201 + 1 from rfl, List.replicate_succ] at more
  obtain ⟨s, buf, fresh, run, byte, element, header, item, prior, waiting, saved, exit⟩ :=
    beginSuffix more (by simp) pos bound opcode env runtime
  have start := extra.restartWith env.separate (fun nz =>
    ⟨retainedSpan (env.reserved.status nz).1 (status nz), (env.reserved.status nz).2⟩) prior
  have factor := env.safe.inv
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at factor
  have inputs := extra.nopInputsWith (retainedSpan factor.1 factor.2.1)
    env.reserved.factor prior header
  have parse := Script.Interpreter.Token.read_of_lt (op := op) (by omega)
    (List.replicate 202 97)
  have reader := extra.reader.mono (fun _ h => h.1)
  have code := run.mapped prog.reader.code prog.reader.exec reader
  have size : (op :: List.replicate 202 97).length = 203 := by simp
  rw [← size] at extra
  obtain ⟨before, after, path, ret, step, pc, restored, failed, out, frame, done⟩ :=
    overSuffix prog extra prior start inputs parse code waiting exit
  obtain ⟨stack, stored, reads⟩ :=
    suffixPayload pos bound env byte element header item prior start frame
  have payload := stored.1
  rw [encode_positive pos bound, List.length_singleton] at payload
  refine ⟨before, after, buf, fresh, run.append path, ret, step, byte, element,
    overItem pc restored failed stack payload reads done ?_⟩
  intro nz
  obtain ⟨span, gap⟩ := env.reserved.status nz
  exact ⟨gap, element.1.apart (span.mono fun _ h => .inl h)⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
