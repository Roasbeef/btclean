import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputScript

/-!
  # The effective x86-64 output script length

  Checked claims:
  * Each active script has a bounded measured length.
  * The same caller reaches the CompactSize return with that length in its SHA stream.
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

/-- Every output supplies a script within the actual transaction limits. -/
theorem OutputHeld.scriptBound (held : OutputHeld tx i hash sig method ptr q n m) :
    held.item.scriptPubKey.code.val.length ≤ 2 ^ 20 :=
  SerializerOutputs.script (i := i) (sig := sig) (method := method.toUInt32)
    held.ctx.space.bounds held.ctx.size held.active

/-- The eight-byte amount leaves room for the longest length encoding. -/
theorem OutputHeld.prefixRoom (held : OutputHeld tx i hash sig method ptr q n m) :
    held.amountBytes.length + 9 < 2 ^ 64 := by
  have width : (Codec.encode held.item.value).length = 8 := encodeBitVecLE_length _ _
  rw [OutputHeld.amountBytes, List.length_append, width]
  have := held.room
  omega

/-- A reached output writer after writing the amount and script length. -/
structure OutputCounted (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (v : State) : Prop where
  /-- The effective output remains available. -/
  held : OutputHeld tx i hash sig method ptr q n v.mem
  /-- Both callers and the saved output slot survived the nested calls. -/
  output : WireOutputSlots v.mem (TxCopy.outputRow n)
  /-- The actual script slice and the measured caller are still live. -/
  state : VariableCounted (btcdAMD64WriteTxOutBufBase + 183) (outputProgram tx.body i n method)
    (word held.item.scriptPubKey.code.val.length) held.item.scriptPubKey.code.val.length
    held.amountBytes q.fsBase v

/-- The checked writer sends the count before the payload. -/
def OutputLengthUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (scratch : Memory) (s v : State) : Prop :=
  ∃ port : AmountWritten tx i hash sig method ptr q n s, ∃ t,
    let link := btcdAMD64WriteTxOutBufBase + 183
    let src := outputProgram tx.body i n method
    let len := port.held.item.scriptPubKey.code.val.length
    VariableCall port.held.ctx.space.outputs.grant link src (word len) len
      port.held.amountBytes s t ∧
    VariablePrefix link src (word len) len port.held.amountBytes scratch t v

/-- The writer for each effective output appends its actual length
after the amount, with an independent stack for the SHA response. -/
theorem AmountWritten.transmitLength (port : AmountWritten tx i hash sig method ptr q n s)
    (scratch : Memory) :
    ∃ v, OutputLengthUpdate tx i hash sig method ptr q n scratch s v ∧
      OutputCounted tx i hash sig method ptr q n v := by
  obtain ⟨t, call⟩ := port.scriptCall
  have small := lt_of_le_of_lt port.held.scriptBound (by decide : 2 ^ 20 < 2 ^ 32)
  obtain ⟨v, update, frame, counted⟩ := call.entry.prefix call.ready small port.held.prefixRoom
    scratch
  have kept := call.frame.trans frame
  rw [call.tls, port.caller.2.2.1] at counted
  exact ⟨v, ⟨port, t, call, update⟩, port.held.after kept (by decide),
    port.live.slots.keep kept le_rfl, counted⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
