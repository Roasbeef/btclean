import BtcLean.Impl.ISA.X86.EngineWitnessSigningOutputsCall

/-!
  # The measured x86-64 output writer payloads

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
  {output : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The actual output row supplies its entire amount and script header,
including the zero-length case for blank SINGLE entries. -/
theorem OutputInvocation.fields (inv : OutputInvocation tx i hash sig method ptr q n t) :
    let x := inv.held.ctx.effective.outputs.val[n]'inv.held.active
    readLE t.mem (t.regs 6) 8 = x.value.toBitVec ∧
    readLE t.mem (t.regs 6 + 16) 8 = word x.scriptPubKey.code.val.length ∧
    readLE t.mem (t.regs 6 + 24) 8 = readLE t.mem (t.regs 6 + 16) 8 ∧
    ShaReply.argument t.mem (readLE t.mem (t.regs 6 + 8) 8)
      (readLE t.mem (t.regs 6 + 16) 8) = x.scriptPubKey.code.val ∧
    x.scriptPubKey.code.val.length ≤ 2 ^ 20 := by
  rw [inv.record]
  have row := inv.held.ctx.outputIndexed inv.held.regular inv.held.active
  obtain ⟨amount, len, data⟩ := row.fields
  exact ⟨amount, len, row.capacity, data, SerializerOutputs.script (i := i) (n := n)
    (sig := sig) (method := method.toUInt32) inv.held.ctx.space.bounds
    inv.held.ctx.size inv.held.active⟩

/-- Each active comparison reaches the linked writer call through the
actual indexed load while retaining the same current stream. -/
theorem OutputCursor.send (cur : OutputCursor tx i hash sig method ptr q n s)
    (active : n < cur.ctx.effective.outputs.val.length) :
    ∃ t, CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t ∧
      OutputInvocation tx i hash sig method ptr q n t := by
  obtain ⟨u, save, site⟩ := cur.save active
  obtain ⟨t, go, inv⟩ := site.invoke
  exact ⟨t, hashAccess_trace (save.trans go), inv⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
