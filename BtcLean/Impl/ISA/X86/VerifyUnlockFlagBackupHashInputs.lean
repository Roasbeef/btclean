import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupPath

/-!
  # The locking reader following a flagged OP_DUP

  The checked first read preserves code and the locking script
  object. All OP_DUP writes miss these protected fields, including
  those made during array growth and both external transfers.

  Checked claims:
  * The projected caller and every protected image survive OP_DUP.
  * The reader still has the original script end and the exact suffix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig tail signature key : List UInt8} {address : Word}
  {m : Memory} {op : UInt8}

/-- Every protected caller read after the key copy agrees
with the corresponding read at locking interpreter entry. -/
theorem ThroughDup.reads (h : ThroughDup flags sig tail signature key ptr address m s t u)
    (a : Word) (k : Nat) (safe : Protected live low sp (registers 9) a k) :
    readLE u.mem a k = readLE s.mem a k := by
  have obj := h.lock.call.2.2.2.2.2.1
  have same := h.copy.effects a k (StackItems.prior _ (reserved.low safe.1))
    (safe.2.1.storeField 16 120 (by decide)) (safe.2.2.1.storeField 736 24 (by decide))
    (by rw [obj]; exact safe.2.2.1.storeField 1984 24 (by decide))
  exact same.trans (h.lock.read h.run.entry.2.2.2.2.1 a k
    (Eval.Numeric.childGap h.lock.inputs.copy.depth safe.2.1)
    (stackPrefix safe.2.2.1 (by decide))
    (safe.2.2.1.storeField 2304 40 (by decide)) (safe.2.2.2 (by decide)))

/-- The original locking object supplies the same end pointer,
and the next linked reader can fetch from the advanced cursor. -/
theorem ThroughDup.reader
    (h : ThroughDup flags sig (op :: tail) signature key ptr address m s t u) :
    EndAt u.mem (s.regs 6) (data + word (118 :: op :: tail).length) ∧
    Eval.Reader permissions u.mem (0 + coreAMD64EvalScriptBase) sp 0x6000 (data + 1)
      (op :: tail).length := by
  have obj : Protected live low sp (registers 9) (s.regs 6) 32 := by
    rw [h.lock.call.2.2.2.2.2.2.1]
    change Protected live low sp (registers 9) (registers 6) 32
    exact ⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩
  have prog := h.lock.program
  have env := h.lock.inputs
  have reader := prog.reader
  have same : readLE u.mem (s.regs 6) 8 = readLE s.mem (s.regs 6) 8 := by
    simpa using h.reads _ _ (obj.field 0 8 (by decide))
  have header : Storage u.mem (s.regs 6) data (118 :: op :: tail).length := by
    unfold Storage
    erw [same, h.reads _ _ (obj.field 28 4 (by decide))]
    exact prog.storage
  have mapped := Eval.preserve h.run.path reader.code reader.exec
  have fit : 1 + (op :: tail).length ≤ (118 :: op :: tail).length := by simp [Nat.add_comm]
  refine ⟨⟨data, _, header, prog.view.bound, ?_⟩, fun i hi => ?_, reader.exec, reader.safe,
    ⟨reader.script.1.field 1 _ fit, reader.script.2.1.field 1 _ fit,
      reader.script.2.2.field 1 _ fit⟩, env.readable.field 1 1 (by simp), reader.read,
    reader.write, reader.key⟩
  · rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  exact (h.copy.effects.byte (StackItems.prior _ (reserved.low env.reader))
    (Eval.Payload.textAway env.copy.write reader.exec)
    ((Eval.Payload.textAway prog.write reader.exec).storeField 736 24 (by decide))
    (Eval.Payload.textAway env.copy.output.2.2.1 reader.exec) hi).trans (mapped i hi)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
