import BtcLean.Impl.ISA.RV64.EngineWitnessSigningOutputsResume

/-!
  # Testing the exhausted RV64 output loop

  Checked claims:
  * At equality the checked branch passes over the entire row call.
  * The working body, effective stream, caller and witness flag stay live.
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

/-- The output loop ends at the witness check with the entire counted
output list already supplied to the running SHA state. -/
structure OutputsComplete (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (u : State) : Prop where
  /-- The caller still supplies both arrays, version and lock time. -/
  ctx : WireBody baseMem tx i h sig method ptr u.mem
  /-- The SHA state includes all inputs and outputs in order. -/
  ready : WireWriter u.mem
    (SerializerOutputs.bytes ctx.effective ctx.effective.outputs.val.length)
  /-- The loop exits immediately before the witness check. -/
  pc : u.pc = btcdRV64TxEncodeBodyBase + 476
  /-- The caller stack pointer and goroutine remain unchanged. -/
  caller : u.regs 2 = bodySP ∧ u.regs 27 = 0x6000
  /-- The transaction pointer remains the working body. -/
  source : u.regs 5 = signingSP + 72
  /-- The live count and cursor both agree with the output length. -/
  endIndex : u.regs 8 = word ctx.effective.outputs.val.length ∧ u.regs 8 = u.regs 7

/-- At the measured count, the signed comparison bypasses every row
read and reaches the witness check with the full output prefix. -/
theorem OutputCursor.exit (cursor : OutputCursor baseMem tx i h sig method ptr n t)
    (done : n = outputCount tx.body i method) :
    ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
      OutputsComplete baseMem tx i h sig method ptr u := by
  obtain ⟨u, run, loc, regs, mem⟩ := cursor.test done.le
  rw [ite_eq_right (not_lt_of_ge done.ge)] at loc
  have ctx : WireBody baseMem tx i h sig method ptr u.mem := mem.symm ▸ cursor.ctx
  have size : ctx.effective.outputs.val.length = n := ctx.outputLength.1.trans done.symm
  refine ⟨u, run, ctx, ?_, loc, ?_, ?_, ?_⟩
  · rw [size]
    change WireWriter u.mem (SerializerOutputs.bytes cursor.ctx.effective n)
    rw [mem]; exact cursor.ready
  · rw [regs]; exact cursor.caller
  · rw [regs]; exact cursor.source
  rw [regs, cursor.index, cursor.count, size, done]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
