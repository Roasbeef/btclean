import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputCount

/-!
  # The output count after all x86-64 inputs

  Checked claims:
  * The checked count transmission appends the measured output length to SHA.
  * The live caller, effective body and scratch arguments survive the return.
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

/-- The count call uses the complete input stream and a private SHA
stack. The checked return leaves the same working transaction intact. -/
structure OutputCountSent (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (scratch : Memory) (u v : State) : Prop where
  /-- All original inputs have been consumed. -/
  start : InputsComplete tx i hash sig method ptr q u
  /-- The method and index belong to the nonexceptional signing path. -/
  regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)
  /-- The checked count call submits the actual length from the effective transaction. -/
  path : ∃ s, CheckedTrace (hashAccess permissions) u s ∧
    ∃ call : OutputCountCall tx i hash sig method ptr q s,
      CompactUpdate scratch (Codec.encode tx.body.version ++ Codec.encode call.ctx.effective.inputs)
        inputCountSP (btcdAMD64TxEncodeBodyBase + 539) call.ctx.effective.outputs.val.length s v
  /-- The retained encoder context still supplies every record. -/
  ctx : WireBody tx i hash sig method ptr q v.mem
  /-- The output count follows the complete input prefix at the same receiver. -/
  ready : WireWriter v.mem (SerializerOutputs.bytes ctx.effective 0)

/-- The complete input prefix leaves room for the output count. -/
theorem WireBody.countRoom (ctx : WireBody tx i hash sig method ptr q m) :
    (Codec.encode tx.body.version ++ Codec.encode ctx.effective.inputs).length + 9 < 2 ^ 64 := by
  have bound := SerializerInputs.bound (i := i) (sig := sig) (method := method.toUInt32)
    ctx.space.bounds ctx.size ctx.effective.inputs.val.length
  change (SerializerInputs.bytes ctx.effective ctx.effective.inputs.val.length).length ≤ _ at bound
  rw [SerializerInputs.bytes, List.take_length, List.append_assoc] at bound
  exact lt_of_le_of_lt (Nat.add_le_add_right bound 9) (by decide)

/-- The measured output count extends the stream under every private
SHA stack, including when the effective vector is empty. -/
theorem InputsComplete.transmit (done : InputsComplete tx i hash sig method ptr q u)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (scratch : Memory) :
    ∃ v, OutputCountSent tx i hash sig method ptr q scratch u v := by
  obtain ⟨s, trace, call⟩ := done.send regular
  obtain ⟨v, result⟩ := call.entry.transmit call.ready call.ctx.countRoom scratch
  have ctx := call.ctx.after result.frame (by decide) (result.frame.upper (by decide) (by decide))
  refine ⟨v, done, regular, ⟨s, trace, call, result⟩, ctx, ?_⟩
  rw [SerializerOutputs.start]
  exact result.writer

/-- The count writer returns to the output loop with both error words
nil and the original body frame, segment and zero vector intact. -/
theorem OutputCountSent.returned (sent : OutputCountSent tx i hash sig method ptr q scratch u v) :
    v.pc = btcdAMD64TxEncodeBodyBase + 539 ∧ v.regs 4 = bodySP ∧ v.regs 5 = bodySP + 112 ∧
    v.regs 14 = 0x6000 ∧ v.fsBase = q.fsBase ∧ v.regs 46 = 0 ∧ v.regs 47 = 0 ∧
    v.regs 0 = 0 ∧ v.regs 3 = 0 := by
  obtain ⟨s, _, call, update⟩ := sent.path
  obtain ⟨pc, top, bp, g, fs, lo, hi, ok, err⟩ := update.returned
  exact ⟨pc, top, bp.trans call.caller.1, g, fs.trans call.caller.2, lo, hi, ok, err⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
