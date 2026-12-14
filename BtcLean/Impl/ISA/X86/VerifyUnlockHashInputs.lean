import BtcLean.Impl.ISA.X86.VerifyUnlockCopy
import BtcLean.Impl.ISA.X86.EvalHashDispatch

/-!
  # The x86-64 interpreter inputs retained through OP_DUP

  The second width-one read uses the original script object,
  linked reader and signed branch table. The temporary, inherited
  stack and caller writes all avoid the protected input ranges.

  Checked claims:
  * Protected reads agree with the locking interpreter entry.
  * The original script end and reader remain available for
    OP_HASH160, with a readable byte after OP_DUP.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary move fresh ptr buf data stop array address : Word}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}
  {src endSig : Word} {program tail signature key : List UInt8}
  {items : StackItems.Items} {count : Nat}

open Eval.Dup StackItems BtcLean.Impl.ISA.TokenizerImages

variable {old : Word}

/-- At the position increment after OP_DUP, all protected reads
still agree with the locking interpreter entry. -/
theorem LockStack.readsAfterDup
    (lock : LockStack p live bias sp low fs canary data stop r m program old count items s)
    (after : Eval.AfterRead s.regs s.mem v.mem sp (r 9))
    (kept : Effects (withItems live items) low sp (s.regs 7) v.mem t.mem) :
    ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE s.mem a k := by
  obtain ⟨_, _, _, _, _, stack, _, _, _, _, record, _⟩ := lock.call
  intro a k safe
  have read := kept a k (safe.1.mono fun _ h => .inl h)
    (safe.2.1.storeField 16 120 (by decide)) (safe.2.2.1.storeField 736 24 (by decide))
    (by rw [stack]; exact safe.2.2.1.storeField 1984 24 (by decide))
  rw [read, after _ _ (Eval.Numeric.childGap lock.inputs.copy.depth safe.2.1)
    (stackPrefix safe.2.2.1 (by decide)), record]
  exact Eval.pending_read _ (outside_outputs safe.2.2 (.inr rfl))

/-- The position increment retains the represented script end and
the linked reader for the nonempty suffix after OP_DUP. -/
theorem LockStack.hashInputs
    (lock : LockStack p live bias sp low fs canary data stop r m (118 :: 169 :: tail)
      old count items s)
    (run : CheckedTrace p s v)
    (kept : Effects (withItems live items) low sp (s.regs 7) v.mem t.mem)
    (reads : ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE s.mem a k)
    (safe : Protected live low sp (r 9) (r 6) 32) :
    EndAt t.mem (s.regs 6) stop ∧
    Eval.Reader p t.mem (bias + coreAMD64EvalScriptBase) sp fs (data + 1)
      (169 :: tail).length := by
  have obj : Protected live low sp (r 9) (s.regs 6) 32 := by
    rw [lock.call.2.2.2.2.2.2.1]
    exact safe
  have prog := lock.program
  have env := lock.inputs
  have reader := prog.reader
  have same : readLE t.mem (s.regs 6) 8 = readLE s.mem (s.regs 6) 8 := by
    simpa using reads _ _ (obj.field 0 8 (by decide))
  have header : Storage t.mem (s.regs 6) data (118 :: 169 :: tail).length := by
    unfold Storage
    erw [same, reads _ _ (obj.field 28 4 (by decide))]
    exact prog.storage
  have mapped := Eval.preserve run reader.code reader.exec
  have fit : 1 + (169 :: tail).length ≤ (118 :: 169 :: tail).length := by simp [Nat.add_comm]
  refine ⟨⟨data, _, header, prog.view.bound, ?_⟩, fun i hi => ?_, reader.exec, reader.safe,
    ⟨reader.script.1.field 1 _ fit, reader.script.2.1.field 1 _ fit,
      reader.script.2.2.field 1 _ fit⟩, env.readable.field 1 1 (by simp), reader.read,
    reader.write, reader.key⟩
  · rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  exact (kept.byte (env.reader.mono fun _ h => .inl h)
    (Eval.Payload.textAway env.copy.write reader.exec)
    ((Eval.Payload.textAway prog.write reader.exec).storeField 736 24 (by decide))
    (Eval.Payload.textAway env.copy.output.2.2.1 reader.exec) hi).trans (mapped i hi)

end BtcLean.Impl.ISA.X86.Verify
