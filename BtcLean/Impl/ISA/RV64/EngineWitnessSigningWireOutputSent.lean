import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputCount

/-!
  # The measured RV64 transaction through its output count

  Checked claims:
  * The count is sent after all inputs under an independent SHA stack choice.
  * The transaction and accepted prefix survive the checked return.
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

/-- The body has sent the whole input vector before invoking the output
count helper. The linked return and both nil words are part of this trace. -/
structure OutputCountSent (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (scratch : Memory) (u v : State) : Prop where
  /-- All input rows are present in the running SHA state before this call. -/
  done : InputsComplete baseMem tx i h sig method ptr u
  /-- The same state supplies the call and measured CompactSize transmission. -/
  path : ∃ s, CheckedTrace permissions u s ∧ s.mem = u.mem ∧
    WireCountUpdate scratch (Codec.encode tx.body.version ++ Codec.encode done.ctx.effective.inputs)
      inputCountSP (btcdRV64TxEncodeBodyBase + 384) done.ctx.effective.outputs.val.length s v
  /-- The full caller and the transaction remain live. -/
  ctx : WireBody baseMem tx i h sig method ptr v.mem
  /-- The stream now includes the total output count. -/
  ready : WireWriter v.mem (SerializerOutputs.bytes ctx.effective 0)

/-- Any fresh SHA stack choice admits the actual count transmission,
returning at +384 with the exact prefix that precedes the first output. -/
theorem InputsComplete.transmit (done : InputsComplete baseMem tx i h sig method ptr u)
    (scratch : Memory) : ∃ v, OutputCountSent baseMem tx i h sig method ptr scratch u v := by
  obtain ⟨s, run, mem, entry⟩ := done.countCall
  have fits := done.ctx.inputSize
  have ready : WireWriter s.mem
      (Codec.encode tx.body.version ++ Codec.encode done.ctx.effective.inputs) := by
    rw [mem]; exact done.ready
  obtain ⟨v, update⟩ := entry.transmit ready (by omega) scratch
  have data := done.ctx
  rw [← mem] at data
  have ctx := update.restore data done.ctx.space.bounds
  refine ⟨v, done, ⟨s, run, mem, update⟩, ctx, ?_⟩
  rw [SerializerOutputs.start]
  exact update.writer

/-- The count return restores the body stack, goroutine and nil error. -/
theorem OutputCountSent.returned (sent : OutputCountSent baseMem tx i h sig method ptr
    scratch u v) :
    v.pc = btcdRV64TxEncodeBodyBase + 384 ∧ v.regs 2 = bodySP ∧ v.regs 27 = 0x6000 ∧
      v.regs 10 = 0 ∧ v.regs 11 = 0 := by
  obtain ⟨_, _, _, run⟩ := sent.path
  exact run.returned

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
