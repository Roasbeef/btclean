import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePayloadUpdate

/-!
  # The sequence word of the x86-64 signing input

  Checked claims:
  * The input writer reads the sequence at offset 88 from the same effective record.
  * The final SHA reply precedes the actual caller return to the body.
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

/-- The saved row, its actual sequence and the original buffer
supply the final four-byte transmission for this input. -/
theorem InputPort.sequenceWord (port : InputPort tx i hash sig method ptr q n prior 135 t) :
    WireWordPort tx.body true port.held.item.sequence prior
      (TxCopy.row (TxCopy.position i n method.toUInt32)) t := by
  obtain ⟨top, _, gor, _, low, high⟩ := port.caller
  obtain ⟨_, _, tab, obj, _, row, buf, _, room⟩ := port.input
  exact ⟨port.held.ctx.space, port.ready, port.pc, ⟨top, gor, low, high⟩, port.result.1,
    ⟨tab, obj, row, buf, room⟩, port.held.row.1,
    (port.held.ctx.indexed port.held.active).fields.2.2.2.2⟩

/-- The final sequence append and checked return from the input writer. -/
def InputSequenceUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (scratch : Memory) (t z : State) :
    Prop :=
  ∃ port : InputPort tx i hash sig method ptr q n prior 135 t, ∃ v,
    WireWordWritten port.held.ctx.space.outputs.grant true port.held.item.sequence prior
      scratch t v ∧ Returns (hashAccess port.held.ctx.space.outputs.grant) v (· = z)

/-- The body encoder after completing one effective input. -/
structure InputReturned (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (z : State) : Prop where
  /-- The original cursor, total count and table pointer can all be restored. -/
  held : InputHeld tx i hash sig method ptr q n z.mem
  /-- The receiver contains one more complete input. -/
  ready : WireWriter z.mem (SerializerInputs.bytes held.ctx.effective (n + 1))
  /-- The caller is reached through the measured return word. -/
  pc : z.pc = btcdAMD64TxEncodeBodyBase + 472
  /-- The stack, BP, thread and zero vector match the encoder. -/
  caller : z.regs 4 = bodySP ∧ z.regs 5 = bodySP + 112 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = q.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- Both error words are nil. -/
  result : z.regs 0 = 0 ∧ z.regs 3 = 0

/-- The reached sequence transfer and the input helper's return
complete the next canonical input encoding under any private stack. -/
theorem InputPort.transmitSequence (origin : InputHeld tx i hash sig method ptr q n m)
    (port : InputPort tx i hash sig method ptr q n origin.scriptBytes 135 t)
    (scratch : Memory) :
    ∃ z, InputSequenceUpdate tx i hash sig method ptr q n origin.scriptBytes scratch t z ∧
      InputReturned tx i hash sig method ptr q n z := by
  have fits : origin.scriptBytes.length + 4 < 2 ^ 64 := by
    rw [InputHeld.scriptBytes, List.length_append]
    exact origin.scriptRoom
  obtain ⟨v, sent⟩ := port.sequenceWord.transmit fits scratch
  have input := port.input.keep sent.frame (by decide)
  have held := port.held.after sent.frame (by decide)
  obtain ⟨z, ret, pc, top, bp, gor, tls, low, high, mem, ok⟩ :=
    sent.exit port.held.ctx.space input.2.1 (by decide)
  refine ⟨z, ⟨port, v, sent, ret⟩, mem.symm ▸ held, ?_, pc,
    ⟨top, bp.trans input.1, gor, tls.trans port.caller.2.2.2.1, low, high⟩, ok⟩
  change WireWriter z.mem (SerializerInputs.bytes origin.ctx.effective (n + 1))
  rw [mem, ← origin.encoded]
  exact sent.ready

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
