import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsRead

/-!
  # The x86-64 input loop continuation

  Checked claims:
  * The next comparison reloads the original vector and incremented index.
  * At exhaustion the checked branch preserves the complete encoded input prefix.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The successful return path after one input increments the saved
cursor and reloads all three working pointers and counts. -/
theorem InputHeld.resume (held : InputHeld tx i hash sig method ptr q n s.mem)
    (ready : WireWriter s.mem (SerializerInputs.bytes held.ctx.effective (n + 1)))
    (pc : s.pc = btcdAMD64TxEncodeBodyBase + 472) (ok : s.regs 0 = 0)
    (caller : s.regs 4 = bodySP ∧ s.regs 5 = bodySP + 112 ∧ s.regs 14 = 0x6000 ∧
      s.fsBase = q.fsBase ∧ s.regs 46 = 0 ∧ s.regs 47 = 0) :
    ∃ t, CheckedTrace (hashAccess held.ctx.space.outputs.grant) s t ∧
      InputCursor tx i hash sig method ptr q (n + 1) t := by
  obtain ⟨top, base, gor, seg, low, high⟩ := caller
  have img := SigningSerial.bodyEncoder ready.linked
  obtain ⟨_, t, step, loc, sp, bp, g, fs, lo, hi, dx, tab, count, idx, mem⟩ :=
    serializerInputsBack (p := held.ctx.space.outputs.grant) (f := s.flags) (fs := s.fsBase)
      img.1 img.2.1 (cloneRead (CloneOutput.prior held.ctx.space) (by decide)) top ok
  rw [← pc] at step
  rw [held.index, word] at idx
  refine ⟨t, hashAccess_trace step, mem.symm ▸ held.ctx, ?_, ?_, held.active, loc,
    ⟨sp, bp.trans base, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩,
    ⟨dx.trans held.ctx.saved.2.2.1, ?_, count.trans held.slots.2⟩, ?_⟩
  · change WireWriter t.mem (SerializerInputs.bytes held.ctx.effective (n + 1))
    rw [mem]; exact ready
  · change LoopInputs t.mem held.ctx.effective.inputs.val.length
    rw [mem]; exact held.slots
  · rw [mem]; exact tab.trans held.slots.1
  rw [idx, word, BitVec.ofNat_add]
  rfl

/-- At the measured count the comparison reaches the output path,
leaving the version and the entire input vector in the receiver. -/
theorem InputCursor.finish (cur : InputCursor tx i hash sig method ptr q n s)
    (done : n = cur.ctx.effective.inputs.val.length) :
    ∃ t, CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t ∧
      t.pc = btcdAMD64TxEncodeBodyBase + 483 ∧ t.regs = s.regs ∧
      t.fsBase = s.fsBase ∧ t.mem = s.mem ∧ WireWriter t.mem
        (Codec.encode tx.body.version ++ Codec.encode cur.ctx.effective.inputs) := by
  obtain ⟨t, step, pc, regs, fs, mem⟩ := cur.test
  rw [ite_eq_right (Nat.not_lt.mpr done.ge)] at pc
  refine ⟨t, hashAccess_trace step, pc, regs, fs, mem, ?_⟩
  rw [mem]
  have ready := (congrArg (fun k => WireWriter s.mem
    (SerializerInputs.bytes cur.ctx.effective k)) done).mp cur.ready
  rw [SerializerInputs.bytes, List.take_length, List.append_assoc] at ready
  exact ready

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
