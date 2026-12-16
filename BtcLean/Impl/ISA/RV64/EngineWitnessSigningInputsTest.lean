import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsStart

/-!
  # Branching on the live RV64 input count

  Checked claims:
  * An active cursor selects exactly the row call branch.
  * Exhaustion reaches the output count with all registers and memory unchanged.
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

/-- The live index is signed-smaller than the measured count exactly
on active iterations. The branch leaves the whole state except PC intact. -/
theorem InputCursor.test (cursor : InputCursor baseMem tx i h sig method ptr n t)
    (le : n ≤ inputCount tx.body method) :
    ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
      u.pc = btcdRV64TxEncodeBodyBase +
        (if n < inputCount tx.body method then 320 else 362) ∧
      u.regs = t.regs ∧ u.mem = t.mem := by
  have img := SigningSerial.bodyMethod cursor.ready.linked
  obtain ⟨u, run, loc, regs, mem⟩ := serializerInputsTest
    (p := cursor.ctx.space.outputs.grant) (r := t.regs) img.1 img.2.1
  rw [← cursor.pc] at run
  refine ⟨u, run, ?_, regs, mem⟩
  rw [loc, cursor.index, cursor.count]
  rcases le.eq_or_lt with eq | lt
  · rw [eq, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  have bound := (inputCount_bounds (method := method) cursor.ctx.data.valid
    cursor.ctx.space.bounds).2
  rw [ite_eq_left (cloneBounds (bound.trans (by decide)) lt).1, ite_eq_left lt]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
