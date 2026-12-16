import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsResume

/-!
  # The output boundary of the RV64 input loop

  Checked claims:
  * The exhausted position branches directly to the output count.
  * The retained stream contains the entire encoded input vector.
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

/-- At exhaustion, the actual comparison reaches the output code
without dereferencing the end pointer or changing the input prefix. -/
theorem InputCursor.finish
    (cursor : InputCursor baseMem tx i h sig method ptr (inputCount tx.body method) t) :
    ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
      u.pc = btcdRV64TxEncodeBodyBase + 362 ∧ u.regs = t.regs ∧ u.mem = t.mem ∧
      WireWriter u.mem (Codec.encode tx.body.version ++
        Codec.encode cursor.ctx.effective.inputs) := by
  obtain ⟨u, step, pc, regs, mem⟩ := cursor.test le_rfl
  rw [ite_eq_right (lt_irrefl _)] at pc
  refine ⟨u, step, pc, regs, mem, ?_⟩
  rw [mem]
  have ready := (congrArg (fun k => WireWriter t.mem (SerializerInputs.bytes
    cursor.ctx.effective k)) cursor.ctx.length.symm).mp cursor.ready
  rw [SerializerInputs.bytes, List.take_length, List.append_assoc] at ready
  exact ready

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
