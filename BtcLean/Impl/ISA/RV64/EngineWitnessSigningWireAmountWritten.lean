import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountResponse

/-!
  # The RV64 output amount in the signing stream

  Checked claims:
  * The checked sender reaches the SHA update on the selected output.
  * The result retains all script operands for the subsequent length.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The amount has been written and the output frame still holds
the current row and the original interface. -/
structure AmountWritten (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (v : State) : Prop where
  /-- The current row still belongs to the same effective vector. -/
  held : OutputHeld baseMem tx i h sig method ptr n v.mem
  /-- The stream now includes the measured amount at this index. -/
  live : OutputLive baseMem tx i h sig method ptr n
    (SerializerOutputs.bytes held.ctx.effective n ++ Codec.encode held.item.value) v.mem
  /-- The SHA service returns to the checked amount call site. -/
  pc : v.pc = btcdRV64WriteTxOutBufBase + 168
  /-- The caller and thread agree with the reached helper. -/
  caller : v.regs 2 = wireOutputSP ∧ v.regs 27 = 0x6000
  /-- The full eight-byte write succeeds with a nil error. -/
  result : v.regs 10 = 8 ∧ v.regs 11 = 0 ∧ v.regs 12 = 0

/-- The reached output writer sends its eight measured bytes through
a guarded SHA write under the chosen private scratch. -/
def AmountUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (scratch : Memory) (s v : State) : Prop :=
  ∃ inv : OutputInvocation baseMem tx i h sig method ptr n s,
    ∃ t, CheckedTrace inv.held.ctx.space.outputs.grant s t ∧
      ∃ call : AmountCall baseMem tx i h sig method ptr n t,
        ShaWriteRequest (btcdRV64WriteTxOutBufBase + 168)
          (SerializerOutputs.bytes call.held.ctx.effective n)
            (Codec.encode call.held.item.value) t ∧
        ShaWriteGrant scratch (btcdRV64WriteTxOutBufBase + 168)
          (SerializerOutputs.bytes call.held.ctx.effective n)
            (Codec.encode call.held.item.value) t v

/-- Any active output contributes exactly its own amount before the
caller tests the returned error and reads the script. -/
theorem OutputInvocation.transmitAmount (inv : OutputInvocation baseMem tx i h sig method ptr n s)
    (scratch : Memory) :
    ∃ v, AmountUpdate baseMem tx i h sig method ptr n scratch s v ∧
      AmountWritten baseMem tx i h sig method ptr n v := by
  obtain ⟨t, path, call⟩ := inv.send
  have ask := call.request
  obtain ⟨v, reply⟩ := ask.grant scratch
  have live : OutputLive baseMem tx i h sig method ptr n
      (SerializerOutputs.bytes call.held.ctx.effective n) t.mem :=
    ⟨call.held, call.ready, call.slots⟩
  have done := live.written reply call.caller.1 call.args.1
  exact ⟨v, ⟨inv, t, path, call, ask, reply⟩, done.held, done, reply.pc,
    ⟨reply.caller.1.trans call.caller.1, reply.caller.2.trans call.caller.2⟩,
    reply.result.1.trans call.args.2.2.1, reply.result.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
