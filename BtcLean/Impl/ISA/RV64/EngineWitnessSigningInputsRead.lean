import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsSend

/-!
  # The five effective fields of an RV64 input writer call

  Checked claims:
  * The entered slot supplies exactly the hash, index, script length, script and sequence.
  * The actual slice never exceeds the original 25-byte locking program.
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

/-- The actual input writer is mapped at the reached PC. -/
theorem InputInvocation.loaded (inv : InputInvocation baseMem tx i h sig method ptr n t) :
    Text.Mapped t.pc btcdRV64WriteTxInBuf t.mem := by
  rw [inv.pc]
  exact (SigningSerial.inputMethod inv.ready.linked).1

/-- The row in x14 yields the independently specified record, including
the counted script read through the pointer and length in that same row. -/
theorem InputInvocation.fields (inv : InputInvocation baseMem tx i h sig method ptr n t) :
    let src := t.regs 14
    let item := inv.held.ctx.effective.inputs.val[n]'inv.held.active
    ShaReply.argument t.mem src 32 = item.prevout.txid.val ∧
    (readLE t.mem (src + 32) 4).truncate 32 = item.prevout.vout.toBitVec ∧
    readLE t.mem (src + 48) 8 = word item.scriptSig.code.val.length ∧
    ShaReply.argument t.mem (readLE t.mem (src + 40) 8) (readLE t.mem (src + 48) 8) =
      item.scriptSig.code.val ∧
    (readLE t.mem (src + 88) 4).truncate 32 = item.sequence.toBitVec ∧
    item.scriptSig.code.val.length ≤ 25 := by
  rw [inv.record]
  obtain ⟨id, vout, len, bytes, seq⟩ := (inv.held.ctx.indexed inv.held.active).fields
  exact ⟨id, vout, len, bytes, seq, SerializerInputs.script (n := n) (i := i)
    (body := tx.body) (method := method.toUInt32) (sig := sig) inv.held.ctx.size inv.held.active⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
