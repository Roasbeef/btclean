import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLive

/-!
  # The RV64 previous hash is appended to the current byte prefix

  Checked claims:
  * The measured transaction identifier supplies the next 32 bytes of the receiver.
  * The writer returns nil at the +92 link with both nested frames intact.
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

/-- The outpoint frame after sending its transaction ID. -/
structure HashWritten (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (v : State) : Prop where
  /-- The body still identifies the same effective record. -/
  held : InputHeld baseMem tx i h sig method ptr n v.mem
  /-- The live digest includes this record's measured transaction ID. -/
  state : PointLive baseMem tx i h sig method ptr n
    (SerializerInputs.bytes held.ctx.effective n ++ held.item.prevout.txid.val) v.mem
  /-- The actual writer returns to the outpoint error test. -/
  pc : v.pc = btcdRV64WriteOutPointBufBase + 92
  /-- The outpoint frame and thread survive. -/
  caller : v.regs 2 = wirePointSP ∧ v.regs 27 = 0x6000
  /-- The full hash length is reported with a nil error. -/
  result : v.regs 10 = 32 ∧ v.regs 11 = 0 ∧ v.regs 12 = 0

/-- The reached Write accepts only the slice in its live arguments.
Each independent scratch choice produces the same 32-byte update. -/
theorem WireHashCall.write (call : WireHashCall baseMem tx i h sig method ptr n u)
    (scratch : Memory) :
    ∃ v, ShaWriteGrant scratch (btcdRV64WriteOutPointBufBase + 92)
      (SerializerInputs.bytes call.held.ctx.effective n) call.held.item.prevout.txid.val u v ∧
      HashWritten baseMem tx i h sig method ptr n v := by
  obtain ⟨v, reply⟩ := call.request.grant scratch
  obtain ⟨obj, row, len, _⟩ := call.args
  have live : PointLive baseMem tx i h sig method ptr n
      (SerializerInputs.bytes call.held.ctx.effective n) u.mem :=
    ⟨call.held, call.ready, row ▸ call.point, row ▸ call.input⟩
  have after := live.written reply call.caller.1 obj
  exact ⟨v, reply, after.held, after, reply.pc,
    ⟨reply.caller.1.trans call.caller.1, reply.caller.2.trans call.caller.2⟩,
    reply.result.1.trans len, reply.result.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
