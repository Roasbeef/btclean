import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsCall

/-!
  # Loading the actual row from the RV64 serializer

  Checked claims:
  * The active slot read uses the original pointer table grant.
  * Both variants of the effective header reach the linked input writer.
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

/-- At every active position the checked call loads the slot that the
signing pass edited, with all eight arguments from the same state. -/
theorem InputCursor.invoke (cursor : InputCursor baseMem tx i h sig method ptr n t)
    (lt : n < inputCount tx.body method) :
    ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
      InputInvocation baseMem tx i h sig method ptr n u := by
  obtain ⟨v, before, pc, regs, held, ready, addr⟩ := cursor.save lt
  have indexed := held.ctx.indexed held.active
  have image := SigningSerial.bodyMethod ready.linked
  have prior := CloneOutput.prior cursor.ctx.space
  have access : DataAccess cursor.ctx.space.outputs.grant.readable (v.regs 6) 8 := by
    rw [addr, indexed.address]
    exact (signingAccess cursor.ctx.space indexed.valid).1
  have version : DataAccess cursor.ctx.space.outputs.grant.readable (v.regs 5) 4 := by
    rw [regs, cursor.source]
    exact ⟨by decide, (readable (by decide)).mono prior.2.1⟩
  obtain ⟨u, run, loc, link, top, g, table, hash, proto, value, row, buf, len, cap, mem⟩ :=
    serializerInputsCall (p := cursor.ctx.space.outputs.grant) image.1 image.2.1
      ((readable (by decide)).mono prior.2.1) (by decide)
      ((congrFun regs 2).trans cursor.caller.1) access version
  rw [← pc] at run
  obtain ⟨_, _, itab, obj, zero, _, data, count, full⟩ := held.ctx.saved
  rw [serializerWord, zero] at proto
  rw [addr, indexed.slot] at row
  rw [regs, cursor.source, held.ctx.data.fields.version] at value
  refine ⟨u, before.trans run, mem.symm ▸ held, ?_, loc, link,
    ⟨top, g.trans ((congrFun regs 27).trans cursor.caller.2)⟩,
    ⟨table.trans itab, hash.trans obj⟩, ⟨proto, value⟩, row,
    ⟨buf.trans data, len.trans count, cap.trans full⟩⟩
  change WireWriter u.mem (SerializerInputs.bytes cursor.ctx.effective n)
  rw [mem]
  exact ready

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
