import BtcLean.Impl.ISA.RV64.EngineWitnessSigningOutputsSend

/-!
  # The data at the RV64 output writer

  Checked claims:
  * The amount and locking script come from the actual record in x14.
  * The active script fits the transaction allowance.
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

variable {prior : List UInt8} {n : Nat}

/-- The callee maps the measured output writer. -/
theorem OutputInvocation.loaded (inv : OutputInvocation baseMem tx i h sig method ptr n t) :
    Text.Mapped t.pc btcdRV64WriteTxOutBuf t.mem := by
  rw [inv.pc]
  exact (SigningSerial.outputMethod inv.ready.linked).1

/-- The actual row supplies the amount, script and capacity. Even
the blank case has a checked length and an empty payload. -/
theorem OutputInvocation.fields (inv : OutputInvocation baseMem tx i h sig method ptr n t) :
    let src := t.regs 14
    let item := inv.held.ctx.effective.outputs.val[n]'inv.held.active
    readLE t.mem src 8 = item.value.toBitVec ∧
    readLE t.mem (src + 16) 8 = word item.scriptPubKey.code.val.length ∧
    readLE t.mem (src + 24) 8 = readLE t.mem (src + 16) 8 ∧
    ShaReply.argument t.mem (readLE t.mem (src + 8) 8) (readLE t.mem (src + 16) 8) =
      item.scriptPubKey.code.val ∧
    item.scriptPubKey.code.val.length ≤ 2 ^ 20 := by
  rw [inv.record]
  have row := inv.held.ctx.outputIndexed inv.held.active
  obtain ⟨amount, len, bytes⟩ := row.fields
  exact ⟨amount, len, row.capacity, bytes, SerializerOutputs.script (n := n) (i := i)
    (body := tx.body) (method := method.toUInt32) (sig := sig) inv.held.ctx.space.bounds
    inv.held.ctx.size inv.held.active⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
