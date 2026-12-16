import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsCall

/-!
  # The measured x86-64 input writer payloads

  Checked claims:
  * Every field of the invoked record is read from its active argument.
  * Each checked active cursor reaches the writer under the original grants.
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

/-- The actual row supplies the outpoint hash, index, script length,
script payload and sequence of the effective input. -/
theorem InputInvocation.fields (inv : InputInvocation tx i hash sig method ptr q n t) :
    let x := inv.held.ctx.effective.inputs.val[n]'inv.held.active
    ShaReply.argument t.mem (t.regs 6) 32 = x.prevout.txid.val ∧
    (readLE t.mem (t.regs 6 + 32) 4).truncate 32 = x.prevout.vout.toBitVec ∧
    readLE t.mem (t.regs 6 + 48) 8 = word x.scriptSig.code.val.length ∧
    ShaReply.argument t.mem (readLE t.mem (t.regs 6 + 40) 8)
      (readLE t.mem (t.regs 6 + 48) 8) = x.scriptSig.code.val ∧
    (readLE t.mem (t.regs 6 + 88) 4).truncate 32 = x.sequence.toBitVec := by
  rw [inv.record]
  exact (inv.held.ctx.indexed inv.held.active).fields

/-- Each active comparison reaches the linked writer call through the
actual indexed load while retaining the same current stream. -/
theorem InputCursor.send (cur : InputCursor tx i hash sig method ptr q n s)
    (active : n < cur.ctx.effective.inputs.val.length) :
    ∃ t, CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t ∧
      InputInvocation tx i hash sig method ptr q n t := by
  obtain ⟨u, save, site⟩ := cur.save active
  obtain ⟨t, go, inv⟩ := site.invoke
  exact ⟨t, hashAccess_trace (save.trans go), inv⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
