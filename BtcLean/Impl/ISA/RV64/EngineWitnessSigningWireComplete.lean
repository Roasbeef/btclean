import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireRecord

/-!
  # The exhausted input cursor in the RV64 serializer

  Checked claims:
  * The output branch inherits the caller and the measured transaction.
  * The input stream length agrees with the effective count.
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

/-- The body encoder reaches the output path with an intact caller,
the edited transaction and the exact independent input encoding. -/
structure InputsComplete (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (u : State) : Prop where
  /-- The original input and output records still supply all fields. -/
  ctx : WireBody baseMem tx i h sig method ptr u.mem
  /-- The running hash includes the version, count and every input in order. -/
  ready : WireWriter u.mem (Codec.encode tx.body.version ++ Codec.encode ctx.effective.inputs)
  /-- The reached PC starts the output branch. -/
  pc : u.pc = btcdRV64TxEncodeBodyBase + 362
  /-- The stack and goroutine belong to the body encoder. -/
  caller : u.regs 2 = bodySP ∧ u.regs 27 = 0x6000
  /-- The transaction base remains the edited body. -/
  source : u.regs 5 = signingSP + 72
  /-- The cursor and effective count agree at exit. -/
  endIndex : u.regs 8 = word ctx.effective.inputs.val.length ∧ u.regs 8 = u.regs 7

/-- A cursor exactly at the measured count takes the real exit with
all transaction data, the original receiver and no further row access. -/
theorem InputCursor.exit
    (cursor : InputCursor baseMem tx i h sig method ptr (inputCount tx.body method) t) :
    ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
      InputsComplete baseMem tx i h sig method ptr u := by
  obtain ⟨u, step, loc, regs, mem, ready⟩ := cursor.finish
  have ctx : WireBody baseMem tx i h sig method ptr u.mem := mem.symm ▸ cursor.ctx
  refine ⟨u, step, ctx, ready, loc, ?_, ?_, ?_⟩
  · rw [regs]; exact cursor.caller
  · rw [regs]; exact cursor.source
  rw [regs, cursor.index, cursor.count, ctx.length]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
